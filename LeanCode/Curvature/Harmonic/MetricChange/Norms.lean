import Curvature.Harmonic.MetricChange.Substitution
import Curvature.Harmonic.Finish.Coefficient.Norms

/-!
# Comparing target metric norms

For `st:fd019-3:metric-change`, the target size uses a sum of the three
L² norms. On the same ordered arrays, the square-sum norm costs at most
this sum and at least the sum divided by √3. On an open set the norms
depend only on the values of the smooth fields there.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

open Extension.Ball.Density
open RicciCoordinates (Mat)
open LimitNotation (hSize)

variable {V : Set X} {f g : X → Mat 3}

theorem targetSize_congr (ho : IsOpen V) (he : EqOn f g V) : targetSize V f = targetSize V g := by
  have hh (x : X) (hx : x ∈ V) := he.eventuallyEq_of_mem (ho.mem_nhds hx)
  have he' : f =ᵐ[volume.restrict V] g :=
    (ae_restrict_mem ho.measurableSet).mono fun _ hx => he hx
  have h₁ : D₁ f =ᵐ[volume.restrict V] D₁ g := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact congrArg first (hh x hx).fderiv_eq
  have h₂ : D₂ f =ᵐ[volume.restrict V] D₂ g := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hd : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g :=
      (hh x hx).eventuallyEq_nhds.mono fun _ hy => hy.fderiv_eq
    exact congrArg second hd.fderiv_eq
  simp only [targetSize, eLpNorm_congr_ae he', eLpNorm_congr_ae h₁, eLpNorm_congr_ae h₂]

theorem targetSize_eq_ordered (ho : IsOpen V) (f : X → Mat 3) :
    targetSize V f = eLpNorm f ⊤ (volume.restrict V) +
      orderedSize ⟨V,ho⟩ 2 2 f (D₁ f) (D₂ f) := by
  simp [targetSize, orderedSize]

theorem hSize_le_orderedSize (ho : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) :
    hSize V 2 f ≤ orderedSize ⟨V,ho⟩ 2 2 f (D₁ f) (D₂ f) := by
  rw [← Finish.h2_eq_hSize ho hf]
  simpa only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl] using! Finish.h2_le_sum V f

theorem orderedSize_le_hSize (ho : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hd : OrderedData ⟨V,ho⟩ 2 2 f (D₁ f) (D₂ f)) :
    orderedSize ⟨V,ho⟩ 2 2 f (D₁ f) (D₂ f) ≤ ENNReal.ofReal (Real.sqrt 3) * hSize V 2 f := by
  rw [← Finish.h2_eq_hSize ho hf]
  have hfin : Finish.h2 V f < ⊤ := (Finish.h2_le_sum V f).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hd.value.2, hd.first.2⟩, hd.second.2⟩)
  apply (ENNReal.toReal_le_toReal hd.finite.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have he : (Finish.h2 V f).toReal = Sobolev.Ball.Q ⟨V,ho⟩ 2 f (D₁ f) (D₂ f) := by
    simp only [Sobolev.Ball.Q, Sobolev.Ball.size, if_pos (by decide : 1 ≤ 2), if_pos le_rfl,
      Finish.h2, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
    erw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨ENNReal.pow_ne_top hd.value.2.ne, ENNReal.pow_ne_top hd.first.2.ne⟩)
      (ENNReal.pow_ne_top hd.second.2.ne),
      ENNReal.toReal_add (ENNReal.pow_ne_top hd.value.2.ne) (ENNReal.pow_ne_top hd.first.2.ne)]
    simp only [ENNReal.toReal_pow]
  rw [he]
  exact Sobolev.Ball.sum_le_Q_two hd

end Curvature.Harmonic.MetricChange
