import Mathlib


abbrev LiWangW_Label (n : ℕ) := Fin n → Bool

abbrev LiWangW_BlockLabel (n : ℕ) (k : Fin n) := {j : Fin n // j ≠ k} → Bool

def LiWangW_insertBit {n : ℕ} (k : Fin n) (s : Bool) (u : LiWangW_BlockLabel n k) :
    LiWangW_Label n := fun j => if h : j = k then s else u ⟨j, h⟩

def LiWangW_flipBit {n : ℕ} (j : Fin n) (x : LiWangW_Label n) : LiWangW_Label n :=
  fun i => if i = j then !(x i) else x i

def LiWangW_prefixWeight {n : ℕ} (j : Fin n) (x : LiWangW_Label n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i < j ∧ x i = true).card

/-- Unnormalized column of the signed Pauli sum in §5. -/
noncomputable def LiWangW_wColumn {n : ℕ} (x : LiWangW_Label n) (y : LiWangW_Label n) : ℂ :=
  ∑ j : Fin n, if y = LiWangW_flipBit j x then (-1 : ℂ) ^ LiWangW_prefixWeight j x else 0

/-- All matrix-unit coordinates of the physical operator E on the
complement of k, tensored with the identity on k. -/
noncomputable def LiWangW_overlap {n : ℕ} (k : Fin n)
    (E : Matrix (LiWangW_BlockLabel n k) (LiWangW_BlockLabel n k) ℂ)
    (x y : LiWangW_Label n) : ℂ :=
  ∑ s : Bool, ∑ u : LiWangW_BlockLabel n k, ∑ v : LiWangW_BlockLabel n k,
    star (LiWangW_wColumn x (LiWangW_insertBit k s u)) * E u v *
      LiWangW_wColumn y (LiWangW_insertBit k s v)

def LiWangW_strongestSubset {n : ℕ} (S : Finset (LiWangW_Label n)) : Prop :=
  ∀ k : Fin n, ∀ E : Matrix (LiWangW_BlockLabel n k) (LiWangW_BlockLabel n k) ℂ,
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → LiWangW_overlap k E x y = 0) →
      ∃ lam : ℂ, ∀ u v : LiWangW_BlockLabel n k,
        E u v = if u = v then lam else 0


/-- Li–Wang, Quantum 7 (2023) 1101, §5 after Example 2:
a subset of the specified generalized W basis of the asserted cardinality
is locally stable across every bipartition. Single-qubit complements give
the equivalent strongest-nonlocality criterion of source Theorem 3(b). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ S : Finset (LiWangW_Label n),
      S.card = 2 ^ n - 2 ^ (n - 2) ∧
      LiWangW_strongestSubset S
