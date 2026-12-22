import Curvature.Einstein.FixedCylinder.Geometry

/-!
# Cartesian metric norms on the comparison cylinder

Definition 70.4 (`st:fd094-1:chart`) sums the suprema over spacetime
multi-indices. Step 1 of `st:fd094-1:comparison` obtains this sum from
the bound on individual ordered words on the two-sided cylinder.
-/

open Metric Set
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior

open Einstein (X SpatialVector Sym point entryEquiv eta)
open Einstein.Filled.Ordered (array)
open Sobolev (MultiIndex indices coordinateDirections directional axis)

/-- Sum of the uniform Euclidean array lengths, including time derivatives
and the order-zero term on the two closed time faces. -/
def modelNorm (τ : ℝ) (q : ℕ) (g : X → Sym 4) : ℝ≥0∞ :=
  ∑ α ∈ indices 4 q, ⨆ t ∈ Icc 0 τ, ⨆ x ∈ ball (0 : SpatialVector) (5/4),
    ENNReal.ofReal ‖entryEquiv 4 (directional (coordinateDirections α) g (point t x))‖

variable {τ b a : ℝ} {q : ℕ} {g : X → Sym 4}

theorem model_partial_le (hb : 0 ≤ b) (hg : modelNorm τ q g ≤ ENNReal.ofReal b)
    {α : MultiIndex 4} (hα : ∑ i, α i ≤ q) {t : ℝ} (ht : t ∈ Icc 0 τ)
    {x : SpatialVector} (hx : x ∈ ball (0 : SpatialVector) (5/4)) :
    ‖entryEquiv 4 (directional (coordinateDirections α) g (point t x))‖ ≤ b := by
  refine (ENNReal.ofReal_le_ofReal_iff hb).mp (le_trans ?_ hg)
  unfold modelNorm
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Sobolev.mem_indices.mpr hα))
  exact le_iSup₂_of_le t ht (le_iSup₂_of_le x hx le_rfl)

private theorem card_indices_le (d q : ℕ) : (indices d q).card ≤ (q+1) ^ d := by
  have h : indices d q ⊆ Mixed.subindices (fun _ => q) := by
    intro α hα
    refine Mixed.mem_subindices.mpr fun i => ?_
    exact (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Sobolev.mem_indices.mp hα)
  simpa [Mixed.subindices, Fintype.card_piFinset] using Finset.card_le_card h

/-- Each multi-index is read in its canonical order, so this estimate
does not require commuting derivatives. -/
theorem modelNorm_le_of_cylinderNorm
    (hg : Einstein.FixedCylinder.cylinderNorm τ q g ≤ ENNReal.ofReal b) :
    modelNorm τ q g ≤ ENNReal.ofReal (((q : ℝ) + 1) ^ 4 * b) := by
  calc
    _ ≤ ∑ _α ∈ indices 4 q, ENNReal.ofReal b := by
      refine Finset.sum_le_sum fun α hα => iSup₂_le fun t ht => iSup₂_le fun x hx => ?_
      have ht' : t ∈ Icc (-τ) τ := ⟨(neg_nonpos.mpr (ht.1.trans ht.2)).trans ht.1, ht.2⟩
      have hl : (Mixed.word α).length = ∑ i, α i := by
        simpa using (Sobolev.coordinateDirections_perm (Mixed.word α)).length_eq
      have hi := hl.trans_le (Sobolev.mem_indices.mp hα)
      have he : (Mixed.word α).map axis = coordinateDirections α := by
        simp only [Mixed.word, axis, List.map_flatMap, List.map_replicate, coordinateDirections]
      have hw : ENNReal.ofReal ‖array _ g t x (Mixed.word α).get‖ ≤
          Einstein.FixedCylinder.cylinderNorm τ q g :=
        le_iSup₂_of_le _ hi (le_iSup_of_le (Mixed.word α).get
          (le_iSup₂_of_le t ht' (le_iSup₂_of_le x hx le_rfl)))
      change ENNReal.ofReal ‖entryEquiv 4
        (directional ((List.ofFn (Mixed.word α).get).map axis) g (point t x))‖ ≤ _ at hw
      rw [List.ofFn_get, he] at hw
      exact hw.trans hg
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast card_indices_le 4 q)) _

/-- The chart constant at order `q` is exactly `(q + 1) ^ 4 * C q`.
The original data order and the amplitude are unchanged. -/
theorem modelNorm_development {C : ℕ → ℝ} {h k : Einstein.ConstraintFields.Field} {V : Set X}
    (d : Einstein.FixedCylinder.Development τ a C h k V g) (q : ℕ) :
    modelNorm τ q (fun z => g z - eta) ≤ ENNReal.ofReal ((((q : ℝ) + 1) ^ 4 * C q) * a) := by
  rw [mul_assoc]
  exact modelNorm_le_of_cylinderNorm (d.small q)

end Curvature.Exterior
