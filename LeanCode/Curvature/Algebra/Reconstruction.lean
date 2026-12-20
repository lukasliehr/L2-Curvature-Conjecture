import Curvature.Algebra.Blocks

/-!
# Reconstructing the table from the signed trace

Step 1 of Lemma 122.6 (`st:cartan-wave:factor-three`). We prove the table
identity without cyclic symmetry so that it applies to the output of the
quadratic polynomial as well. Cyclic symmetry gives the last trace equation.
-/

noncomputable section

namespace Curvature.WeylArray

def spatialPart (U : Components) : FourArray Spatial :=
  fun i j k l => U i.succ j.succ k.succ l.succ

variable {U : Components}

theorem spatialPart_symm (h : PairSymm U) : PairSymm (spatialPart U) where
  first i j k l := h.first i.succ j.succ k.succ l.succ
  second i j k l := h.second i.succ j.succ k.succ l.succ
  exchange i j k l := h.exchange i.succ j.succ k.succ l.succ

theorem E_symm (h : PairSymm U) : (E U).IsSymm :=
  Matrix.IsSymm.ext fun i j => h.exchange 0 j.succ 0 i.succ

theorem ricci_split (U : Components) (b d : Slot) :
    ricci U b d = -U 0 b 0 d + ∑ i : Spatial, U i.succ b i.succ d := by
  rw [ricci, sum_slots]
  simp

theorem E_trace (h : PairSkew U) (ht : ∀ b d, ricci U b d = 0) : (E U).trace = 0 := by
  have t := ht 0 0
  rw [ricci_split, h.first_diag, neg_zero, zero_add] at t
  rw [trace_entries, ← t]
  exact Finset.sum_congr rfl fun i _ => h.reverse 0 i.succ 0 i.succ

theorem spatialRicci_eq_E (ht : ∀ b d, ricci U b d = 0) :
    spatialRicci (spatialPart U) = E U := by
  apply Matrix.ext
  intro i j
  have t := ht i.succ j.succ
  rw [ricci_split] at t
  change (∑ k : Spatial, U k.succ i.succ k.succ j.succ) = U 0 i.succ 0 j.succ
  linarith only [t]

/-- The three mixed traces isolate the three differences of magnetic entries. -/
theorem H_symm (h : PairSkew U) (ht : ∀ b d, ricci U b d = 0) : (H U).IsSymm := by
  have mixed (k : Slot) : U 1 0 1 k + U 2 0 2 k + U 3 0 3 k = 0 := by
    have t := ht 0 k
    rw [ricci_split, h.first_diag, neg_zero, zero_add, Fin.sum_univ_three] at t
    exact t
  have t₁ := mixed 1
  have t₂ := mixed 2
  have t₃ := mixed 3
  simp only [h.second_diag, zero_add, add_zero] at t₁ t₂ t₃
  rw [h.reverse 2 0 2 1, h.first 3 0 3 1] at t₁
  rw [h.reverse 3 0 3 2, h.first 1 0 1 2, add_comm] at t₂
  rw [h.reverse 1 0 1 3, h.first 2 0 2 3] at t₃
  have bar (k : Spatial) : H U (barL k) (barR k) - H U (barR k) (barL k) = 0 := by
    rw [sub_eq_add_neg]
    fin_cases k
    · exact t₁
    · exact t₂
    · exact t₃
  apply Matrix.IsSymm.ext
  intro i j
  exact sub_eq_zero.mp (spatial_pair_zero (fun k l => H U k l - H U l k)
    (fun k l => by ring) bar j i)

theorem H_trace (h : IsWeyl U) : (H U).trace = 0 := by
  rw [trace_entries, Fin.sum_univ_three]
  exact h.cyclic 0 1 2 3

/-- Apply the three-dimensional expression to two complementary pairs. -/
theorem spatialModel_bar {A : Block} (ha : A.IsSymm) (ht : A.trace = 0) (i j : Spatial) :
    spatialModel A (barL i) (barR i) (barL j) (barR j) = -A i j := by
  have diag := ht
  rw [trace_entries, Fin.sum_univ_three] at diag
  rw [← ha.apply i j]
  unfold spatialModel
  rw [ht]
  fin_cases i <;> fin_cases j <;> simp +decide [delta, barL, barR] <;> linarith! only [diag]

theorem spatial_block (h : PairSymm U) (ht : ∀ b d, ricci U b d = 0)
    (i j : Spatial) : U (left i) (right i) (left j) (right j) = -E U i j := by
  have h₃ := (three_dimensional (spatialPart_symm h)).2
  rw [spatialRicci_eq_E ht] at h₃
  change spatialPart U (barL i) (barR i) (barL j) (barR j) = _
  rw [h₃, spatialModel_bar (E_symm h) (E_trace h.toPairSkew ht)]

/-- The trace and the pair symmetries suffice to reconstruct all entries. -/
theorem reconstruct (h : PairSymm U) (ht : ∀ b d, ricci U b d = 0) :
    U = W (E U) (H U) := by
  apply table_ext h.toPairSkew (W_skew _ _)
  · intro i j
    exact (W_tt (E U) (H U) i j).symm
  · intro i j
    exact (W_ts (E U) (H U) i j).symm
  · intro i j
    rw [W_st, h.exchange]
    exact (H_symm h.toPairSkew ht).apply i j
  · intro i j
    rw [W_ss, spatial_block h ht]

/-- The complete decomposition asserted in Lemma 122.6. -/
theorem IsWeyl.decomposition (h : IsWeyl U) :
    U = W (E U) (H U) ∧ (E U).IsSymm ∧ (H U).IsSymm ∧
      (E U).trace = 0 ∧ (H U).trace = 0 :=
  ⟨reconstruct h.toPairSymm h.trace, E_symm h.toPairSymm,
    H_symm h.toPairSkew h.trace, E_trace h.toPairSkew h.trace, H_trace h⟩

end Curvature.WeylArray
