import Target

private def bitWeight {n : ℕ} (x : LiWangW_Label n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

private def blockWeight {n : ℕ} {k : Fin n} (u : LiWangW_BlockLabel n k) : ℕ :=
  (Finset.univ.filter fun j : {j : Fin n // j ≠ k} => u j = true).card

private def dropBit {n : ℕ} (k : Fin n) (x : LiWangW_Label n) : LiWangW_BlockLabel n k :=
  fun j => x j.1

private def flipBlockBit {n : ℕ} {k : Fin n} (j : {j : Fin n // j ≠ k})
    (u : LiWangW_BlockLabel n k) : LiWangW_BlockLabel n k :=
  fun i => if i = j then !(u i) else u i

private lemma insertBit_self {n : ℕ} (k : Fin n) (s : Bool) (u : LiWangW_BlockLabel n k) :
    LiWangW_insertBit k s u k = s := by
  simp [LiWangW_insertBit]

private lemma insertBit_ne {n : ℕ} (k : Fin n) (s : Bool) (u : LiWangW_BlockLabel n k)
    (j : Fin n) (hj : j ≠ k) :
    LiWangW_insertBit k s u j = u ⟨j, hj⟩ := by
  simp [LiWangW_insertBit, hj]

private lemma dropBit_insertBit {n : ℕ} (k : Fin n) (s : Bool) (u : LiWangW_BlockLabel n k) :
    dropBit k (LiWangW_insertBit k s u) = u := by
  funext j
  simp [dropBit, LiWangW_insertBit, j.2]

private lemma insertBit_dropBit {n : ℕ} (k : Fin n) (x : LiWangW_Label n) :
    LiWangW_insertBit k (x k) (dropBit k x) = x := by
  funext j
  by_cases h : j = k
  · subst h; simp [LiWangW_insertBit]
  · simp [LiWangW_insertBit, dropBit, h]

private lemma insertBit_eq_iff {n : ℕ} (k : Fin n) (s t : Bool)
    (u v : LiWangW_BlockLabel n k) :
    LiWangW_insertBit k s u = LiWangW_insertBit k t v ↔ s = t ∧ u = v := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hk := congrFun h k
      simpa [LiWangW_insertBit] using hk
    · funext j
      have hj := congrFun h j.1
      simpa [LiWangW_insertBit, j.2] using hj
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma flipBit_self {n : ℕ} (j : Fin n) (x : LiWangW_Label n) :
    LiWangW_flipBit j x j = !(x j) := by
  simp [LiWangW_flipBit]

private lemma flipBit_ne {n : ℕ} (j i : Fin n) (h : i ≠ j) (x : LiWangW_Label n) :
    LiWangW_flipBit j x i = x i := by
  simp [LiWangW_flipBit, h]

private lemma flipBit_flipBit {n : ℕ} (j : Fin n) (x : LiWangW_Label n) :
    LiWangW_flipBit j (LiWangW_flipBit j x) = x := by
  funext i
  by_cases h : i = j
  · subst h; simp [LiWangW_flipBit]
  · simp [LiWangW_flipBit, h]

private lemma flipBit_comm {n : ℕ} (i j : Fin n) (x : LiWangW_Label n) :
    LiWangW_flipBit i (LiWangW_flipBit j x) = LiWangW_flipBit j (LiWangW_flipBit i x) := by
  funext t
  by_cases hi : t = i
  · subst hi
    by_cases hj : t = j
    · subst hj; simp [LiWangW_flipBit]
    · simp [LiWangW_flipBit, hj]
  · by_cases hj : t = j
    · subst hj; simp [LiWangW_flipBit, hi]
    · simp [LiWangW_flipBit, hi, hj]

private lemma flipBit_eq_flipBit_iff {n : ℕ} (i j : Fin n) (x : LiWangW_Label n) :
    LiWangW_flipBit i x = LiWangW_flipBit j x ↔ i = j := by
  constructor
  · intro h
    by_contra hne
    have hi := congrFun h i
    simp [LiWangW_flipBit, hne] at hi
  · rintro rfl; rfl

private lemma flipBit_eq_iff {n : ℕ} (j : Fin n) (x y : LiWangW_Label n) :
    y = LiWangW_flipBit j x ↔ x = LiWangW_flipBit j y := by
  constructor <;> intro h <;> subst h <;> simp [flipBit_flipBit]

private lemma flipBlockBit_flipBlockBit {n : ℕ} {k : Fin n} (j : {j : Fin n // j ≠ k})
    (u : LiWangW_BlockLabel n k) :
    flipBlockBit j (flipBlockBit j u) = u := by
  funext i
  by_cases h : i = j
  · subst h; simp [flipBlockBit]
  · simp [flipBlockBit, h]

private lemma flipBit_insertBit_self {n : ℕ} (k : Fin n) (s : Bool)
    (u : LiWangW_BlockLabel n k) :
    LiWangW_flipBit k (LiWangW_insertBit k s u) = LiWangW_insertBit k (!s) u := by
  funext j
  by_cases h : j = k
  · subst h; simp [LiWangW_flipBit, LiWangW_insertBit]
  · simp [LiWangW_flipBit, LiWangW_insertBit, h]

private lemma flipBit_insertBit_ne {n : ℕ} (k : Fin n) (s : Bool)
    (u : LiWangW_BlockLabel n k) (j : {j : Fin n // j ≠ k}) :
    LiWangW_flipBit j.1 (LiWangW_insertBit k s u) =
      LiWangW_insertBit k s (flipBlockBit j u) := by
  funext i
  by_cases hik : i = k
  · subst hik
    have hij : i ≠ j.1 := j.2.symm
    simp [LiWangW_flipBit, LiWangW_insertBit, hij]
  · by_cases hij : i = j.1
    · subst hij
      simp [LiWangW_flipBit, LiWangW_insertBit, flipBlockBit, hik]
    · have hne : (⟨i, hik⟩ : {t : Fin n // t ≠ k}) ≠ j := by
        intro heq
        exact hij (congrArg Subtype.val heq)
      simp [LiWangW_flipBit, LiWangW_insertBit, flipBlockBit, hik, hij, hne]

private lemma prefixWeight_flipBit_self {n : ℕ} (j : Fin n) (x : LiWangW_Label n) :
    LiWangW_prefixWeight j (LiWangW_flipBit j x) = LiWangW_prefixWeight j x := by
  unfold LiWangW_prefixWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hlt, hx⟩ <;> refine ⟨hlt, ?_⟩
  · have hne : i ≠ j := ne_of_lt hlt
    simpa [LiWangW_flipBit, hne] using hx
  · have hne : i ≠ j := ne_of_lt hlt
    simpa [LiWangW_flipBit, hne] using hx

private lemma prefixWeight_flipBit_gt {n : ℕ} {i j : Fin n} (hlt : i < j) (x : LiWangW_Label n) :
    LiWangW_prefixWeight i (LiWangW_flipBit j x) = LiWangW_prefixWeight i x := by
  unfold LiWangW_prefixWeight
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨ht, hx⟩ <;> refine ⟨ht, ?_⟩
  · have hne : t ≠ j := ne_of_lt (lt_trans ht hlt)
    simpa [LiWangW_flipBit, hne] using hx
  · have hne : t ≠ j := ne_of_lt (lt_trans ht hlt)
    simpa [LiWangW_flipBit, hne] using hx

private lemma prefixWeight_flipBit_lt {n : ℕ} {i j : Fin n} (hlt : i < j) (x : LiWangW_Label n) :
    LiWangW_prefixWeight j (LiWangW_flipBit i x) =
      if x i = true then LiWangW_prefixWeight j x - 1 else LiWangW_prefixWeight j x + 1 := by
  unfold LiWangW_prefixWeight
  set A := Finset.univ.filter (fun t : Fin n => t < j ∧ x t = true)
  set B := Finset.univ.filter (fun t : Fin n => t < j ∧ LiWangW_flipBit i x t = true)
  cases hxi : x i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : i ∉ A := by simp [A, hxi]
    have hB : B = insert i A := by
      ext t
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases ht : t = i
      · subst ht; simp [LiWangW_flipBit, hxi, hlt]
      · simp [LiWangW_flipBit, ht]
    rw [hB, Finset.card_insert_of_notMem hnot]
  · simp only [↓reduceIte]
    have hmem : i ∈ A := by simp [A, hlt, hxi]
    have hB : B = A.erase i := by
      ext t
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases ht : t = i
      · subst ht; simp [LiWangW_flipBit, hxi]
      · simp [LiWangW_flipBit, ht]
    rw [hB, Finset.card_erase_of_mem hmem]

private lemma neg_one_pow_prefixWeight_flipBit_lt {n : ℕ} {i j : Fin n} (hlt : i < j)
    (x : LiWangW_Label n) :
    (-1 : ℂ) ^ LiWangW_prefixWeight j (LiWangW_flipBit i x) =
      -((-1 : ℂ) ^ LiWangW_prefixWeight j x) := by
  rw [prefixWeight_flipBit_lt hlt x]
  cases hxi : x i
  · simp [pow_succ]
  · simp only [↓reduceIte]
    have hpos : 0 < LiWangW_prefixWeight j x := by
      unfold LiWangW_prefixWeight
      exact Finset.card_pos.mpr ⟨i, by simp [hlt, hxi]⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm]
    simp [pow_succ]

private lemma wColumn_eq_of_flipBit {n : ℕ} (j : Fin n) (x : LiWangW_Label n) :
    LiWangW_wColumn x (LiWangW_flipBit j x) = (-1 : ℂ) ^ LiWangW_prefixWeight j x := by
  unfold LiWangW_wColumn
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : LiWangW_flipBit j x ≠ LiWangW_flipBit i x := by
      intro h
      exact hij ((flipBit_eq_flipBit_iff j i x).mp h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma wColumn_symm {n : ℕ} (x y : LiWangW_Label n) :
    LiWangW_wColumn x y = LiWangW_wColumn y x := by
  unfold LiWangW_wColumn
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : y = LiWangW_flipBit j x
  · have hx : x = LiWangW_flipBit j y := (flipBit_eq_iff j x y).mp h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true hx), h, prefixWeight_flipBit_self]
  · have hx : x ≠ LiWangW_flipBit j y := fun h' => h ((flipBit_eq_iff j x y).mpr h')
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false hx)]

private lemma wColumn_star {n : ℕ} (x y : LiWangW_Label n) :
    star (LiWangW_wColumn x y) = LiWangW_wColumn x y := by
  unfold LiWangW_wColumn
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private lemma bitWeight_flipBit {n : ℕ} (j : Fin n) (x : LiWangW_Label n) :
    bitWeight (LiWangW_flipBit j x) =
      if x j = true then bitWeight x - 1 else bitWeight x + 1 := by
  unfold bitWeight
  set A := Finset.univ.filter (fun i : Fin n => x i = true)
  set B := Finset.univ.filter (fun i : Fin n => LiWangW_flipBit j x i = true)
  cases hxj : x j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : j ∉ A := by simp [A, hxj]
    have hB : B = insert j A := by
      ext i
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = j
      · subst hi; simp [LiWangW_flipBit, hxj]
      · simp [LiWangW_flipBit, hi]
    rw [hB, Finset.card_insert_of_notMem hnot]
  · simp only [↓reduceIte]
    have hmem : j ∈ A := by simp [A, hxj]
    have hB : B = A.erase j := by
      ext i
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hi : i = j
      · subst hi; simp [LiWangW_flipBit, hxj]
      · simp [LiWangW_flipBit, hi]
    rw [hB, Finset.card_erase_of_mem hmem]

private lemma bitWeight_flipBit_mod2 {n : ℕ} (j : Fin n) (x : LiWangW_Label n) :
    bitWeight (LiWangW_flipBit j x) % 2 = 1 - bitWeight x % 2 := by
  rw [bitWeight_flipBit]
  cases hxj : x j
  · simp; omega
  · simp only [↓reduceIte]
    have hpos : 0 < bitWeight x := by
      unfold bitWeight
      exact Finset.card_pos.mpr ⟨j, by simp [hxj]⟩
    omega

private lemma blockWeight_flipBlockBit_mod2 {n : ℕ} {k : Fin n} (j : {j : Fin n // j ≠ k})
    (u : LiWangW_BlockLabel n k) :
    blockWeight (flipBlockBit j u) % 2 = 1 - blockWeight u % 2 := by
  unfold blockWeight
  set A := Finset.univ.filter (fun i : {j : Fin n // j ≠ k} => u i = true)
  set B := Finset.univ.filter (fun i : {j : Fin n // j ≠ k} => flipBlockBit j u i = true)
  cases huj : u j
  · have hnot : j ∉ A := by simp [A, huj]
    have hB : B = insert j A := by
      ext i
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = j
      · subst hi; simp [flipBlockBit, huj]
      · simp [flipBlockBit, hi]
    rw [hB, Finset.card_insert_of_notMem hnot]; omega
  · have hmem : j ∈ A := by simp [A, huj]
    have hB : B = A.erase j := by
      ext i
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hi : i = j
      · subst hi; simp [flipBlockBit, huj]
      · simp [flipBlockBit, hi]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨j, hmem⟩
    rw [hB, Finset.card_erase_of_mem hmem]; omega

private lemma bitWeight_insertBit {n : ℕ} (k : Fin n) (s : Bool)
    (u : LiWangW_BlockLabel n k) :
    bitWeight (LiWangW_insertBit k s u) = (if s = true then 1 else 0) + blockWeight u := by
  unfold bitWeight blockWeight
  set A := Finset.univ.filter (fun i : Fin n => LiWangW_insertBit k s u i = true)
  set B := Finset.univ.filter (fun j : {j : Fin n // j ≠ k} => u j = true)
  have hmap : A.erase k = B.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext i
    simp only [A, B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hik, hi⟩
      refine ⟨⟨i, hik⟩, ?_, rfl⟩
      simpa [LiWangW_insertBit, hik] using hi
    · rintro ⟨⟨j, hjk⟩, hj, rfl⟩
      exact ⟨hjk, by simpa [LiWangW_insertBit, hjk] using hj⟩
  have hcard : (A.erase k).card = B.card := by
    rw [hmap, Finset.card_map]
  cases hs : s
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hnot : k ∉ A := by simp [A, LiWangW_insertBit, hs]
    rw [← hcard, Finset.erase_eq_of_notMem hnot]
  · simp only [↓reduceIte]
    have hmem : k ∈ A := by simp [A, LiWangW_insertBit, hs]
    have h1 := Finset.card_erase_add_one hmem
    omega

private lemma wColumn_eq_zero_of_same_parity {n : ℕ} (x y : LiWangW_Label n)
    (h : bitWeight x % 2 = bitWeight y % 2) :
    LiWangW_wColumn x y = 0 := by
  unfold LiWangW_wColumn
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hy
  · exfalso
    have hmod := bitWeight_flipBit_mod2 j x
    rw [← hy] at hmod
    omega
  · rfl

private lemma sum_wColumn_mul {n : ℕ} (x y : LiWangW_Label n) :
    (∑ z : LiWangW_Label n, LiWangW_wColumn x z * LiWangW_wColumn y z) =
      if x = y then (n : ℂ) else 0 := by
  have hstep :
      (∑ z : LiWangW_Label n, LiWangW_wColumn x z * LiWangW_wColumn y z) =
        ∑ i : Fin n, ∑ j : Fin n,
          if LiWangW_flipBit i x = LiWangW_flipBit j y then
            (-1 : ℂ) ^ LiWangW_prefixWeight i x * (-1 : ℂ) ^ LiWangW_prefixWeight j y
          else 0 := by
    have h1 : ∀ z : LiWangW_Label n,
        LiWangW_wColumn x z * LiWangW_wColumn y z =
          ∑ i : Fin n, ∑ j : Fin n,
            (if z = LiWangW_flipBit i x then (-1 : ℂ) ^ LiWangW_prefixWeight i x else 0) *
            (if z = LiWangW_flipBit j y then (-1 : ℂ) ^ LiWangW_prefixWeight j y else 0) := by
      intro z
      unfold LiWangW_wColumn
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (LiWangW_flipBit i x)]
    · by_cases hij : LiWangW_flipBit i x = LiWangW_flipBit j y
      · simp [hij]
      · simp [hij]
    · intro z _ hz
      simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hstep]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n,
          if LiWangW_flipBit i x = LiWangW_flipBit j x then
            (-1 : ℂ) ^ LiWangW_prefixWeight i x * (-1 : ℂ) ^ LiWangW_prefixWeight j x
          else 0) = 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [← mul_pow]
      · intro j _ hji
        have hne : LiWangW_flipBit i x ≠ LiWangW_flipBit j x := by
          intro h
          exact hji ((flipBit_eq_flipBit_iff i j x).mp h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp [hinner]
  · simp only [hxy, ↓reduceIte]
    set f : Fin n → Fin n → ℂ := fun i j =>
      if LiWangW_flipBit i x = LiWangW_flipBit j y then
        (-1 : ℂ) ^ LiWangW_prefixWeight i x * (-1 : ℂ) ^ LiWangW_prefixWeight j y
      else 0
    have hpair : ∀ i j : Fin n, f i j + f j i = 0 := by
      intro i j
      dsimp only [f]
      by_cases hij : i = j
      · subst hij
        have hne : LiWangW_flipBit i x ≠ LiWangW_flipBit i y := by
          intro h
          apply hxy
          have := congrArg (LiWangW_flipBit i) h
          simpa [flipBit_flipBit] using this
        simp [hne]
      · by_cases heq : LiWangW_flipBit i x = LiWangW_flipBit j y
        · have hy : y = LiWangW_flipBit j (LiWangW_flipBit i x) := by
            have := congrArg (LiWangW_flipBit j) heq
            simpa [flipBit_flipBit] using this.symm
          have heq' : LiWangW_flipBit j x = LiWangW_flipBit i y := by
            rw [hy, flipBit_comm, flipBit_flipBit]
          rw [ite_eq_left_of_eq_true _ _ (eq_true heq), ite_eq_left_of_eq_true _ _ (eq_true heq'), hy]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · rw [prefixWeight_flipBit_self, neg_one_pow_prefixWeight_flipBit_lt hlt]
            rw [flipBit_comm, prefixWeight_flipBit_self, prefixWeight_flipBit_gt hlt]
            ring
          · rw [prefixWeight_flipBit_self, prefixWeight_flipBit_gt hgt]
            rw [flipBit_comm, prefixWeight_flipBit_self, neg_one_pow_prefixWeight_flipBit_lt hgt]
            ring
        · have heq' : LiWangW_flipBit j x ≠ LiWangW_flipBit i y := by
            intro h
            apply heq
            have hy : y = LiWangW_flipBit i (LiWangW_flipBit j x) := by
              have := congrArg (LiWangW_flipBit i) h
              simpa [flipBit_flipBit] using this.symm
            rw [hy, flipBit_comm, flipBit_flipBit]
          simp [heq, heq']
    have h2 : (∑ i : Fin n, ∑ j : Fin n, f i j) + (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by
      conv_rhs => rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin n)))]
      calc
        (∑ i : Fin n, ∑ j : Fin n, f i j) + (∑ i : Fin n, ∑ j : Fin n, f i j)
            = (∑ i : Fin n, ∑ j : Fin n, f i j) + (∑ i : Fin n, ∑ j : Fin n, f j i) := by
              congr 1; exact Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, (f i j + f j i) := by
              simp_rw [← Finset.sum_add_distrib]
        _ = ∑ i : Fin n, (0 : ℂ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [hpair]
    have h2' : (2 : ℂ) * (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by
      rw [two_mul]; exact h2
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)

private lemma reconstruct_even {n : ℕ} (f : LiWangW_Label n → ℂ) (z : LiWangW_Label n)
    (hz : bitWeight z % 2 = 0) :
    (n : ℂ) * f z =
      ∑ x ∈ Finset.univ.filter (fun x : LiWangW_Label n => bitWeight x % 2 = 1),
        (∑ z' : LiWangW_Label n, LiWangW_wColumn x z' * f z') * LiWangW_wColumn x z := by
  have hall :
      (∑ x ∈ Finset.univ.filter (fun x : LiWangW_Label n => bitWeight x % 2 = 1),
        (∑ z' : LiWangW_Label n, LiWangW_wColumn x z' * f z') * LiWangW_wColumn x z) =
      ∑ x : LiWangW_Label n,
        (∑ z' : LiWangW_Label n, LiWangW_wColumn x z' * f z') * LiWangW_wColumn x z := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have heven : bitWeight x % 2 = 0 := by omega
    rw [wColumn_eq_zero_of_same_parity x z (by omega), mul_zero]
  rw [hall]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ z' : LiWangW_Label n,
      (∑ x : LiWangW_Label n, LiWangW_wColumn x z' * f z' * LiWangW_wColumn x z) =
        if z' = z then (n : ℂ) * f z else 0 := by
    intro z'
    have hrearr :
        (∑ x : LiWangW_Label n, LiWangW_wColumn x z' * f z' * LiWangW_wColumn x z) =
          f z' * (∑ x : LiWangW_Label n, LiWangW_wColumn z' x * LiWangW_wColumn z x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [wColumn_symm x z', wColumn_symm x z]
      ring
    rw [hrearr, sum_wColumn_mul z' z]
    split_ifs with hzz
    · subst hzz; ring
    · ring
  simp_rw [hinner]
  simp

private noncomputable def applyE {n : ℕ} (k : Fin n)
    (E : Matrix (LiWangW_BlockLabel n k) (LiWangW_BlockLabel n k) ℂ)
    (y z : LiWangW_Label n) : ℂ :=
  ∑ v : LiWangW_BlockLabel n k,
    E (dropBit k z) v * LiWangW_wColumn y (LiWangW_insertBit k (z k) v)

private def labelSplitEquiv {n : ℕ} (k : Fin n) :
    LiWangW_Label n ≃ Bool × LiWangW_BlockLabel n k where
  toFun z := (z k, dropBit k z)
  invFun p := LiWangW_insertBit k p.1 p.2
  left_inv z := insertBit_dropBit k z
  right_inv p := by
    rcases p with ⟨s, u⟩
    ext
    · exact insertBit_self k s u
    · exact congrFun (dropBit_insertBit k s u) _

private lemma overlap_eq_sum_applyE {n : ℕ} (k : Fin n)
    (E : Matrix (LiWangW_BlockLabel n k) (LiWangW_BlockLabel n k) ℂ)
    (x y : LiWangW_Label n) :
    LiWangW_overlap k E x y =
      ∑ z : LiWangW_Label n, LiWangW_wColumn x z * applyE k E y z := by
  unfold LiWangW_overlap applyE
  rw [Fintype.sum_equiv (labelSplitEquiv k)
    (fun z => LiWangW_wColumn x z *
      ∑ v : LiWangW_BlockLabel n k,
        E (dropBit k z) v * LiWangW_wColumn y (LiWangW_insertBit k (z k) v))
    (fun p => LiWangW_wColumn x (LiWangW_insertBit k p.1 p.2) *
      ∑ v : LiWangW_BlockLabel n k,
        E p.2 v * LiWangW_wColumn y (LiWangW_insertBit k p.1 v))]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [wColumn_star]
    ring
  · intro z
    simp [labelSplitEquiv, insertBit_dropBit]

private lemma overlap_transpose {n : ℕ} (k : Fin n)
    (E : Matrix (LiWangW_BlockLabel n k) (LiWangW_BlockLabel n k) ℂ)
    (x y : LiWangW_Label n) :
    LiWangW_overlap k E.transpose x y = LiWangW_overlap k E y x := by
  unfold LiWangW_overlap
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Matrix.transpose_apply, wColumn_star]
  ring

private lemma applyE_opposite_bit {n : ℕ} (k : Fin n)
    (E : Matrix (LiWangW_BlockLabel n k) (LiWangW_BlockLabel n k) ℂ)
    (y : LiWangW_Label n) (u : LiWangW_BlockLabel n k) :
    applyE k E y (LiWangW_insertBit k (!(y k)) u) =
      E u (dropBit k y) * (-1 : ℂ) ^ LiWangW_prefixWeight k y := by
  unfold applyE
  rw [dropBit_insertBit, insertBit_self]
  rw [Finset.sum_eq_single (dropBit k y)]
  · have hflip : LiWangW_insertBit k (!(y k)) (dropBit k y) = LiWangW_flipBit k y := by
      rw [← flipBit_insertBit_self, insertBit_dropBit]
    rw [hflip, wColumn_eq_of_flipBit]
  · intro v _ hv
    have hzero : LiWangW_wColumn y (LiWangW_insertBit k (!(y k)) v) = 0 := by
      unfold LiWangW_wColumn
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with heq
      · exfalso
        by_cases hjk : j = k
        · subst hjk
          have hv' : v = dropBit j y := by
            funext t
            have ht := congrFun heq t.1
            simpa [LiWangW_insertBit, LiWangW_flipBit, dropBit, t.2] using ht
          exact hv hv'
        · have hk := congrFun heq k
          simp [LiWangW_insertBit, LiWangW_flipBit, Ne.symm hjk] at hk
      · rfl
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma applyE_same_bit {n : ℕ} (k : Fin n)
    (E : Matrix (LiWangW_BlockLabel n k) (LiWangW_BlockLabel n k) ℂ)
    (y : LiWangW_Label n) (u : LiWangW_BlockLabel n k) :
    applyE k E y (LiWangW_insertBit k (y k) u) =
      ∑ j : {j : Fin n // j ≠ k},
        E u (flipBlockBit j (dropBit k y)) * (-1 : ℂ) ^ LiWangW_prefixWeight j.1 y := by
  unfold applyE
  rw [dropBit_insertBit, insertBit_self]
  have hterm : ∀ v : LiWangW_BlockLabel n k,
      LiWangW_wColumn y (LiWangW_insertBit k (y k) v) =
        ∑ j : {j : Fin n // j ≠ k},
          if v = flipBlockBit j (dropBit k y) then (-1 : ℂ) ^ LiWangW_prefixWeight j.1 y else 0 := by
    intro v
    unfold LiWangW_wColumn
    have hsplit := Fintype.sum_eq_add_sum_subtype_ne
      (fun j : Fin n => if LiWangW_insertBit k (y k) v = LiWangW_flipBit j y then
        (-1 : ℂ) ^ LiWangW_prefixWeight j y else 0) k
    rw [hsplit]
    have hk0 : (if LiWangW_insertBit k (y k) v = LiWangW_flipBit k y then
        (-1 : ℂ) ^ LiWangW_prefixWeight k y else 0) = 0 := by
      split_ifs with heq
      · exfalso
        have hk := congrFun heq k
        simp [LiWangW_insertBit, LiWangW_flipBit] at hk
      · rfl
    rw [hk0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : LiWangW_insertBit k (y k) v = LiWangW_flipBit j.1 y ↔
        v = flipBlockBit j (dropBit k y) := by
      have hfl : LiWangW_flipBit j.1 y = LiWangW_insertBit k (y k) (flipBlockBit j (dropBit k y)) := by
        conv_lhs => rw [← insertBit_dropBit k y]
        exact flipBit_insertBit_ne k (y k) (dropBit k y) j
      rw [hfl, insertBit_eq_iff]
      simp
    simp [hiff]
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (flipBlockBit j (dropBit k y))]
  · simp
  · intro v _ hv; simp [hv]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma diag_const_of_flip_eq {n : ℕ} {k : Fin n}
    (d : LiWangW_BlockLabel n k → ℂ)
    (hflip : ∀ (u : LiWangW_BlockLabel n k) (j : {j : Fin n // j ≠ k}),
      d (flipBlockBit j u) = d u) :
    ∀ u v : LiWangW_BlockLabel n k, d u = d v := by
  have hdist : ∀ (m : ℕ) (u v : LiWangW_BlockLabel n k),
      (Finset.univ.filter fun j : {j : Fin n // j ≠ k} => u j ≠ v j).card = m → d u = d v := by
    intro m
    induction m with
    | zero =>
      intro u v hcard
      have heq : u = v := by
        funext j
        by_contra hne
        have hpos : 0 < (Finset.univ.filter fun i : {j : Fin n // j ≠ k} => u i ≠ v i).card :=
          Finset.card_pos.mpr ⟨j, by simp [hne]⟩
        omega
      rw [heq]
    | succ m ih =>
      intro u v hcard
      have hpos : 0 < (Finset.univ.filter fun i : {j : Fin n // j ≠ k} => u i ≠ v i).card := by
        omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      set u' := flipBlockBit j u
      have hsub : (Finset.univ.filter fun i : {j : Fin n // j ≠ k} => u' i ≠ v i) =
          (Finset.univ.filter fun i : {j : Fin n // j ≠ k} => u i ≠ v i).erase j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u', flipBlockBit]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false, not_not]
          cases h1 : u i <;> cases h2 : v i <;> simp_all
        · simp [hij]
      have hcard' : (Finset.univ.filter fun i : {j : Fin n // j ≠ k} => u' i ≠ v i).card = m := by
        rw [hsub, Finset.card_erase_of_mem (by simp [hj]), hcard]
        omega
      calc
        d u = d u' := (hflip u j).symm
        _ = d v := ih u' v hcard'
  intro u v
  exact hdist _ u v rfl

private def chosenSubset (n : ℕ) (hn : 3 ≤ n) : Finset (LiWangW_Label n) :=
  Finset.univ.filter fun x : LiWangW_Label n =>
    bitWeight x % 2 = 1 ∨ x ⟨0, by omega⟩ = true

private lemma chosenSubset_card (n : ℕ) (hn : 3 ≤ n) :
    (chosenSubset n hn).card = 2 ^ n - 2 ^ (n - 2) := by
  set S := chosenSubset n hn
  set C := Finset.univ.filter fun x : LiWangW_Label n =>
    bitWeight x % 2 = 0 ∧ x ⟨0, by omega⟩ = false
  have hdisj : Disjoint S C := by
    dsimp only [S, C, chosenSubset]
    rw [Finset.disjoint_filter]
    intro x _ hS hC
    rcases hS with h1 | h2
    · omega
    · rw [hC.2] at h2; exact Bool.noConfusion h2
  have hunion : S ∪ C = Finset.univ := by
    ext x
    simp only [S, C, chosenSubset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    by_cases h1 : bitWeight x % 2 = 1
    · exact Or.inl (Or.inl h1)
    · cases h0 : x ⟨0, by omega⟩
      · exact Or.inr ⟨by omega, rfl⟩
      · exact Or.inl (Or.inr rfl)
  have htot : S.card + C.card = 2 ^ n := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at h1
    have h2 : Fintype.card (LiWangW_Label n) = 2 ^ n := by
      simp [LiWangW_Label]
    omega
  set Rest := {j : Fin n // j.val ≠ 0 ∧ j.val ≠ 1}
  have hRestCard : Fintype.card Rest = n - 2 := by
    have heq : Fintype.card Rest =
        (Finset.univ.filter fun j : Fin n => j.val ≠ 0 ∧ j.val ≠ 1).card :=
      Fintype.card_subtype _
    rw [heq]
    have hfilt : (Finset.univ.filter fun j : Fin n => j.val ≠ 0 ∧ j.val ≠ 1) =
        (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase (⟨1, by omega⟩ : Fin n) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨fun h => h1 (congrArg Fin.val h), fun h => h0 (congrArg Fin.val h)⟩
      · rintro ⟨h1, h0⟩
        exact ⟨fun h => h0 (Fin.ext h), fun h => h1 (Fin.ext h)⟩
    rw [hfilt]
    have h1mem : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n) := by
      simp [Fin.ext_iff]
    rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hCcard : C.card = 2 ^ (n - 2) := by
    have hequiv : {x : LiWangW_Label n // bitWeight x % 2 = 0 ∧ x ⟨0, by omega⟩ = false} ≃
        (Rest → Bool) :=
      { toFun := fun x j => x.1 j.1
        invFun := fun g =>
          let w := (Finset.univ.filter fun j : Rest => g j = true).card
          let b1 : Bool := decide (w % 2 = 1)
          let x : LiWangW_Label n := fun i =>
            if h0 : i.val = 0 then false
            else if h1 : i.val = 1 then b1
            else g ⟨i, h0, h1⟩
          ⟨x, by
            refine ⟨?_, by simp [x]⟩
            have hwt : bitWeight x = (if b1 = true then 1 else 0) + w := by
              unfold bitWeight
              set A := Finset.univ.filter (fun i : Fin n => x i = true)
              set B := Finset.univ.filter (fun j : Rest => g j = true)
              have h0not : (⟨0, by omega⟩ : Fin n) ∉ A := by simp [A, x]
              have hmap : A.erase ⟨1, by omega⟩ = B.map ⟨Subtype.val, Subtype.val_injective⟩ := by
                ext i
                simp only [A, B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_map, Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨hi1, hxi⟩
                  have h1ne : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
                  have h0ne : i.val ≠ 0 := by
                    intro h0
                    have : x i = false := by simp [x, h0]
                    rw [this] at hxi
                    exact Bool.noConfusion hxi
                  refine ⟨⟨i, h0ne, h1ne⟩, ?_, rfl⟩
                  simpa [x, h0ne, h1ne] using hxi
                · rintro ⟨⟨j, hj0, hj1⟩, hgj, rfl⟩
                  refine ⟨fun h => hj1 (congrArg Fin.val h), ?_⟩
                  simpa [x, hj0, hj1] using hgj
              have hcard : (A.erase ⟨1, by omega⟩).card = B.card := by
                rw [hmap, Finset.card_map]
              cases hb : b1
              · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                have h1not : (⟨1, by omega⟩ : Fin n) ∉ A := by simp [A, x, hb]
                change A.card = B.card
                rw [← hcard, Finset.erase_eq_of_notMem h1not]
              · simp only [↓reduceIte]
                have h1mem : (⟨1, by omega⟩ : Fin n) ∈ A := by simp [A, x, hb]
                have h2 := Finset.card_erase_add_one h1mem
                change A.card = 1 + B.card
                omega
            rw [hwt]
            dsimp only [b1]
            by_cases hw : w % 2 = 1 <;> simp [hw] <;> omega⟩
        left_inv := by
          rintro ⟨x, hx0, hxzero⟩
          apply Subtype.ext
          funext i
          by_cases h0 : i.val = 0
          · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
            dsimp only
            rw [hi]
            simp [hxzero]
          · by_cases h1 : i.val = 1
            · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
              dsimp only
              rw [hi]
              simp only [↓reduceDIte, show (1 : ℕ) ≠ 0 by omega]
              set w := (Finset.univ.filter fun j : Rest => x j.1 = true).card
              have hwt : bitWeight x = (if x ⟨1, by omega⟩ = true then 1 else 0) + w := by
                unfold bitWeight
                set A := Finset.univ.filter (fun t : Fin n => x t = true)
                set B := Finset.univ.filter (fun j : Rest => x j.1 = true)
                have hmap : A.erase ⟨1, by omega⟩ = B.map ⟨Subtype.val, Subtype.val_injective⟩ := by
                  ext t
                  simp only [A, B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_map, Function.Embedding.coeFn_mk]
                  constructor
                  · rintro ⟨ht1, hxt⟩
                    have ht1' : t.val ≠ 1 := fun h => ht1 (Fin.ext h)
                    have ht0' : t.val ≠ 0 := by
                      intro ht0
                      have : t = ⟨0, by omega⟩ := Fin.ext ht0
                      rw [this, hxzero] at hxt
                      exact Bool.noConfusion hxt
                    exact ⟨⟨t, ht0', ht1'⟩, hxt, rfl⟩
                  · rintro ⟨⟨j, _, hj1⟩, hxj, rfl⟩
                    exact ⟨fun h => hj1 (congrArg Fin.val h), hxj⟩
                have hcard : (A.erase ⟨1, by omega⟩).card = B.card := by
                  rw [hmap, Finset.card_map]
                cases hx1 : x ⟨1, by omega⟩
                · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                  have h1not : (⟨1, by omega⟩ : Fin n) ∉ A := by simp [A, hx1]
                  change A.card = B.card
                  rw [← hcard, Finset.erase_eq_of_notMem h1not]
                · simp only [↓reduceIte]
                  have h1mem : (⟨1, by omega⟩ : Fin n) ∈ A := by simp [A, hx1]
                  have h2 := Finset.card_erase_add_one h1mem
                  change A.card = 1 + B.card
                  omega
              cases hx1 : x ⟨1, by omega⟩
              · simp [hx1] at hwt
                have : w % 2 = 0 := by omega
                simp [this]
              · simp [hx1] at hwt
                have : w % 2 = 1 := by omega
                simp [this]
            · simp [h0, h1]
        right_inv := by
          intro g
          funext j
          simp [j.2.1, j.2.2] }
    have h1 : C.card = Fintype.card {x : LiWangW_Label n // bitWeight x % 2 = 0 ∧ x ⟨0, by omega⟩ = false} :=
      (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr hequiv, Fintype.card_fun, Fintype.card_bool, hRestCard]
  omega

private lemma chosenSubset_strongest (n : ℕ) (hn : 3 ≤ n) :
    LiWangW_strongestSubset (chosenSubset n hn) := by
  intro k E hE
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSodd : ∀ x : LiWangW_Label n, bitWeight x % 2 = 1 → x ∈ chosenSubset n hn := by
    intro x hx
    simp [chosenSubset, hx]
  have hSeven : ∀ x : LiWangW_Label n, x ⟨0, by omega⟩ = true → x ∈ chosenSubset n hn := by
    intro x hx
    simp [chosenSubset, hx]
  have happly_odd : ∀ y : LiWangW_Label n, bitWeight y % 2 = 1 →
      ∀ z : LiWangW_Label n, bitWeight z % 2 = 0 →
        applyE k E y z = (LiWangW_overlap k E y y / (n : ℂ)) * LiWangW_wColumn y z := by
    intro y hy z hz
    have hrec := reconstruct_even (applyE k E y) z hz
    have hsum :
        (∑ x ∈ Finset.univ.filter (fun x : LiWangW_Label n => bitWeight x % 2 = 1),
          (∑ z' : LiWangW_Label n, LiWangW_wColumn x z' * applyE k E y z') * LiWangW_wColumn x z) =
        LiWangW_overlap k E y y * LiWangW_wColumn y z := by
      rw [Finset.sum_eq_single y]
      · rw [overlap_eq_sum_applyE]
      · intro x hx hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [← overlap_eq_sum_applyE, hE x (hSodd x hx) y (hSodd y hy) hxy, zero_mul]
      · intro h
        exact absurd (by simp [hy]) h
    rw [hsum] at hrec
    have hdiv : (n : ℂ) * applyE k E y z =
        (n : ℂ) * ((LiWangW_overlap k E y y / (n : ℂ)) * LiWangW_wColumn y z) := by
      rw [hrec]
      field_simp [hn0]
    exact mul_left_cancel₀ hn0 hdiv
  have happly_even_zero : ∀ M : Matrix (LiWangW_BlockLabel n k) (LiWangW_BlockLabel n k) ℂ,
      (∀ x ∈ chosenSubset n hn, ∀ y ∈ chosenSubset n hn, x ≠ y → LiWangW_overlap k M x y = 0) →
      ∀ y : LiWangW_Label n, bitWeight y % 2 = 0 → y ⟨0, by omega⟩ = true →
      ∀ z : LiWangW_Label n, bitWeight z % 2 = 0 →
        applyE k M y z = 0 := by
    intro M hM y hy0 hy1 z hz
    have hrec := reconstruct_even (applyE k M y) z hz
    have hsum :
        (∑ x ∈ Finset.univ.filter (fun x : LiWangW_Label n => bitWeight x % 2 = 1),
          (∑ z' : LiWangW_Label n, LiWangW_wColumn x z' * applyE k M y z') * LiWangW_wColumn x z) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxy : x ≠ y := by
        intro h; rw [h] at hx; omega
      rw [← overlap_eq_sum_applyE, hM x (hSodd x hx) y (hSeven y hy1) hxy, zero_mul]
    rw [hsum] at hrec
    exact (mul_eq_zero.mp hrec).resolve_left hn0
  have hsame_off : ∀ u v : LiWangW_BlockLabel n k,
      blockWeight u % 2 = blockWeight v % 2 → u ≠ v → E u v = 0 := by
    intro u v hpar huv
    let sy : Bool := decide (blockWeight v % 2 = 0)
    let y : LiWangW_Label n := LiWangW_insertBit k sy v
    have hy_odd : bitWeight y % 2 = 1 := by
      rw [bitWeight_insertBit]
      dsimp only [sy]
      by_cases hv : blockWeight v % 2 = 0 <;> simp [hv] <;> omega
    let z : LiWangW_Label n := LiWangW_insertBit k (!(y k)) u
    have hz_even : bitWeight z % 2 = 0 := by
      rw [bitWeight_insertBit]; simp only [y, insertBit_self]
      dsimp only [sy]
      by_cases hv : blockWeight v % 2 = 0 <;> simp [hv] <;> omega
    have happ := happly_odd y hy_odd z hz_even
    rw [applyE_opposite_bit, dropBit_insertBit] at happ
    have hwyz : LiWangW_wColumn y z = 0 := by
      unfold LiWangW_wColumn
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with heq
      · exfalso
        by_cases hjk : j = k
        · subst hjk
          have : u = v := by
            funext t
            have ht := congrFun heq t.1
            simpa [z, y, LiWangW_insertBit, LiWangW_flipBit, t.2] using ht
          exact huv this
        · have hk := congrFun heq k
          simp [z, LiWangW_insertBit, LiWangW_flipBit, Ne.symm hjk] at hk
      · rfl
    rw [hwyz, mul_zero] at happ
    have hpow : (-1 : ℂ) ^ LiWangW_prefixWeight k y ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp happ).resolve_right hpow
  have hdiag_eq : ∀ u v : LiWangW_BlockLabel n k, E u u = E v v := by
    refine diag_const_of_flip_eq (fun u => E u u) fun w j => ?_
    let sy : Bool := decide (blockWeight w % 2 = 0)
    let y : LiWangW_Label n := LiWangW_insertBit k sy w
    have hy_odd : bitWeight y % 2 = 1 := by
      rw [bitWeight_insertBit]
      dsimp only [sy]
      by_cases hw : blockWeight w % 2 = 0 <;> simp [hw] <;> omega
    have hlam : LiWangW_overlap k E y y / (n : ℂ) = E w w := by
      let z0 : LiWangW_Label n := LiWangW_insertBit k (!(y k)) w
      have hz0 : bitWeight z0 % 2 = 0 := by
        rw [bitWeight_insertBit]; simp only [y, insertBit_self]
        dsimp only [sy]
        by_cases hw : blockWeight w % 2 = 0 <;> simp [hw] <;> omega
      have happ0 := happly_odd y hy_odd z0 hz0
      rw [applyE_opposite_bit, dropBit_insertBit] at happ0
      have hz0_eq : z0 = LiWangW_flipBit k y := by
        dsimp only [z0, y]
        rw [insertBit_self, flipBit_insertBit_self]
      rw [hz0_eq, wColumn_eq_of_flipBit] at happ0
      have hpow : (-1 : ℂ) ^ LiWangW_prefixWeight k y ≠ 0 := pow_ne_zero _ (by norm_num)
      exact (mul_right_cancel₀ hpow happ0).symm
    let u := flipBlockBit j w
    let z1 : LiWangW_Label n := LiWangW_insertBit k (y k) u
    have hz1 : bitWeight z1 % 2 = 0 := by
      rw [bitWeight_insertBit]; simp only [y, insertBit_self]
      have hbu : blockWeight u % 2 = 1 - blockWeight w % 2 := blockWeight_flipBlockBit_mod2 j w
      dsimp only [sy]
      by_cases hw : blockWeight w % 2 = 0 <;> simp [hw] <;> omega
    have happ1 := happly_odd y hy_odd z1 hz1
    rw [applyE_same_bit, dropBit_insertBit, hlam] at happ1
    have hsum1 :
        (∑ i : {i : Fin n // i ≠ k},
          E u (flipBlockBit i w) * (-1 : ℂ) ^ LiWangW_prefixWeight i.1 y) =
        E u u * (-1 : ℂ) ^ LiWangW_prefixWeight j.1 y := by
      rw [Finset.sum_eq_single j]
      · intro i _ hij
        have hpar : blockWeight u % 2 = blockWeight (flipBlockBit i w) % 2 := by
          rw [blockWeight_flipBlockBit_mod2 j w, blockWeight_flipBlockBit_mod2 i w]
        have hne : u ≠ flipBlockBit i w := by
          intro h
          have hi := congrFun h i
          simp [u, flipBlockBit] at hi
          exact hij hi
        rw [hsame_off u (flipBlockBit i w) hpar hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hz1_eq : z1 = LiWangW_flipBit j.1 y := by
      dsimp only [z1, u, y]
      rw [insertBit_self, flipBit_insertBit_ne]
    rw [hsum1, hz1_eq, wColumn_eq_of_flipBit] at happ1
    have hpow : (-1 : ℂ) ^ LiWangW_prefixWeight j.1 y ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_right_cancel₀ hpow happ1
  have hdiff_off : ∀ u v : LiWangW_BlockLabel n k,
      blockWeight u % 2 ≠ blockWeight v % 2 → E u v = 0 := by
    by_cases hk0 : k = ⟨0, by omega⟩
    · intro u v hpar
      have hEt : ∀ x ∈ chosenSubset n hn, ∀ y ∈ chosenSubset n hn,
          x ≠ y → LiWangW_overlap k E.transpose x y = 0 := by
        intro x hx y hy hxy
        rw [overlap_transpose]
        exact hE y hy x hx hxy.symm
      by_cases hv : blockWeight v % 2 = 1
      · let y : LiWangW_Label n := LiWangW_insertBit k true v
        have hy0 : bitWeight y % 2 = 0 := by
          rw [bitWeight_insertBit]; simp; omega
        have hy1 : y ⟨0, by omega⟩ = true := by
          rw [← hk0]
          exact insertBit_self k true _
        let z : LiWangW_Label n := LiWangW_insertBit k false u
        have hz0 : bitWeight z % 2 = 0 := by
          rw [bitWeight_insertBit]; simp; omega
        have happ := happly_even_zero E hE y hy0 hy1 z hz0
        have hz_eq : z = LiWangW_insertBit k (!(y k)) u := by
          simp [z, y, insertBit_self]
        rw [hz_eq, applyE_opposite_bit, dropBit_insertBit] at happ
        have hpow : (-1 : ℂ) ^ LiWangW_prefixWeight k y ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp happ).resolve_right hpow
      · have hu : blockWeight u % 2 = 1 := by omega
        let y : LiWangW_Label n := LiWangW_insertBit k true u
        have hy0 : bitWeight y % 2 = 0 := by
          rw [bitWeight_insertBit]; simp; omega
        have hy1 : y ⟨0, by omega⟩ = true := by
          rw [← hk0]
          exact insertBit_self k true _
        let z : LiWangW_Label n := LiWangW_insertBit k false v
        have hz0 : bitWeight z % 2 = 0 := by
          rw [bitWeight_insertBit]; simp; omega
        have happ := happly_even_zero E.transpose hEt y hy0 hy1 z hz0
        have hz_eq : z = LiWangW_insertBit k (!(y k)) v := by
          simp [z, y, insertBit_self]
        rw [hz_eq, applyE_opposite_bit, dropBit_insertBit] at happ
        have hpow : (-1 : ℂ) ^ LiWangW_prefixWeight k y ≠ 0 := pow_ne_zero _ (by norm_num)
        have htv := (mul_eq_zero.mp happ).resolve_right hpow
        simpa [Matrix.transpose_apply] using htv
    · let j0 : {j : Fin n // j ≠ k} := ⟨⟨0, by omega⟩, fun h => hk0 h.symm⟩
      have htrue : ∀ u v : LiWangW_BlockLabel n k,
          blockWeight u % 2 ≠ blockWeight v % 2 → v j0 = true → E u v = 0 := by
        intro u v hpar hv0
        let sy : Bool := decide (blockWeight v % 2 = 1)
        let y : LiWangW_Label n := LiWangW_insertBit k sy v
        have hy0 : bitWeight y % 2 = 0 := by
          rw [bitWeight_insertBit]
          dsimp only [sy]
          by_cases hv : blockWeight v % 2 = 1 <;> simp [hv] <;> omega
        have hy1 : y ⟨0, by omega⟩ = true := by
          change LiWangW_insertBit k sy v j0.1 = true
          rw [insertBit_ne k sy v j0.1 j0.2]
          exact hv0
        let z : LiWangW_Label n := LiWangW_insertBit k (!(y k)) u
        have hz0 : bitWeight z % 2 = 0 := by
          rw [bitWeight_insertBit]; simp only [y, insertBit_self]
          dsimp only [sy]
          by_cases hv : blockWeight v % 2 = 1 <;> simp [hv] <;> omega
        have happ := happly_even_zero E hE y hy0 hy1 z hz0
        rw [applyE_opposite_bit, dropBit_insertBit] at happ
        have hpow : (-1 : ℂ) ^ LiWangW_prefixWeight k y ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp happ).resolve_right hpow
      intro u v hpar
      cases hv0 : v j0
      · let v' := flipBlockBit j0 v
        have hv'0 : v' j0 = true := by simp [v', flipBlockBit, hv0]
        have hv'par : blockWeight v' % 2 = blockWeight u % 2 := by
          rw [blockWeight_flipBlockBit_mod2 j0 v]; omega
        let sy : Bool := decide (blockWeight v' % 2 = 1)
        let y : LiWangW_Label n := LiWangW_insertBit k sy v'
        have hy0 : bitWeight y % 2 = 0 := by
          rw [bitWeight_insertBit]
          dsimp only [sy]
          by_cases hv : blockWeight v' % 2 = 1 <;> simp [hv] <;> omega
        have hy1 : y ⟨0, by omega⟩ = true := by
          change LiWangW_insertBit k sy v' j0.1 = true
          rw [insertBit_ne k sy v' j0.1 j0.2]
          exact hv'0
        let z : LiWangW_Label n := LiWangW_insertBit k (y k) u
        have hz0 : bitWeight z % 2 = 0 := by
          rw [bitWeight_insertBit]; simp only [y, insertBit_self]
          dsimp only [sy]
          by_cases hv : blockWeight v' % 2 = 1 <;> simp [hv] <;> omega
        have happ := happly_even_zero E hE y hy0 hy1 z hz0
        rw [applyE_same_bit, dropBit_insertBit] at happ
        have hsum :
            (∑ i : {i : Fin n // i ≠ k},
              E u (flipBlockBit i v') * (-1 : ℂ) ^ LiWangW_prefixWeight i.1 y) =
            E u v * (-1 : ℂ) ^ LiWangW_prefixWeight j0.1 y := by
          rw [Finset.sum_eq_single j0]
          · simp [v', flipBlockBit_flipBlockBit]
          · intro i _ hij
            have hpar' : blockWeight u % 2 ≠ blockWeight (flipBlockBit i v') % 2 := by
              rw [blockWeight_flipBlockBit_mod2 i v']; omega
            have h0' : flipBlockBit i v' j0 = true := by
              simp [flipBlockBit, Ne.symm hij, hv'0]
            rw [htrue u (flipBlockBit i v') hpar' h0', zero_mul]
          · intro h; exact absurd (Finset.mem_univ j0) h
        rw [hsum] at happ
        have hpow : (-1 : ℂ) ^ LiWangW_prefixWeight j0.1 y ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp happ).resolve_right hpow
      · exact htrue u v hpar hv0
  let u0 : LiWangW_BlockLabel n k := fun _ => false
  refine ⟨E u0 u0, fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv
    simp [hdiag_eq u u0]
  · simp only [huv, ↓reduceIte]
    by_cases hpar : blockWeight u % 2 = blockWeight v % 2
    · exact hsame_off u v hpar huv
    · exact hdiff_off u v hpar

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  exact ⟨chosenSubset n hn, chosenSubset_card n hn, chosenSubset_strongest n hn⟩
