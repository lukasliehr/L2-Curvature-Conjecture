import Curvature.Harmonic.DifferenceProducts.Leibniz
import Curvature.Harmonic.DifferenceBounds
import Curvature.Harmonic.Integrability

/-!
# Translated coefficients of the principal part

Steps 2 and 3 of `sc:harmonic:ricci-flat-smooth`. Continuity and
invertibility on a compact neighbourhood of the fixed support suffice for
uniform estimates on all the undifferenced inverse coefficients.
-/

open Filter MeasureTheory Metric
open scoped ENNReal Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference

variable {V : Region₃} {S : Set (X 3)} {Λ : ℝ} {g : X 3 → Mat 3}

theorem uniform_inverse_shift (hc : Comparable V Λ g) (hs : IsCompact S) (ho : S ⊆ V)
    (e : Fin 3) (k : ℕ) (i j : Fin 3) (p : ℝ≥0∞) :
    Uniform (volume.restrict S) p (fun h x => (g (x + k • (h • axis e)))⁻¹ i j) := by
  obtain ⟨r, hr, hsub⟩ := hs.exists_cthickening_subset_open V.isOpen ho
  let T := cthickening r S
  let U : Region₃ := ⟨interior T, isOpen_interior⟩
  have hs' : S ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (closedBall_mem_nhds x hr) (closedBall_subset_cthickening hx r))
  have ht : IsCompact T := hs.cthickening
  letI : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact ht.measure_lt_top⟩
  let f := fun y => (g y)⁻¹ i j
  have hf : MemLp (T.indicator f) p volume :=
    (memLp_indicator_iff_restrict ht.measurableSet).mpr
      ((hc.entry_top ht hsub i j).mono_exponent le_top)
  refine (((uniform_const hf).translate (fun h => k • (h • axis e))).mono_measure
    Measure.restrict_le_self).congr ?_
  filter_upwards [eventually_shift_mem hs hs' e k] with h hh
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  exact Set.indicator_of_mem (interior_subset (hh x hx)) f

end Curvature.RicciCoordinates.Difference
