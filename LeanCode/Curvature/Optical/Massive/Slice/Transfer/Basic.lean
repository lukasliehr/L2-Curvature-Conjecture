import Curvature.Optical.Massive.Slice.Chart
import Curvature.Optical.Massive.Slice.Negative

/-!
# Reading chart estimates in the fixed Fourier spaces

For `st:a16-massive:slice` use the very same shifted inverse in
both realizations. Passing to order zero and then taking the
physical representative leaves the input unchanged. The covariant
gradient of the inverse has the specified positive Fourier bound.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Slice.Transfer

open Sharp (X hSize)
open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Graph (Models Shifted read graphCost graphCost_one)

variable {C₀ h η c C K : ℝ}

def transferCost (C K : ℝ) := max (4*C) (K * graphCost C ^ 2)

theorem one_le_transferCost (hK : 1 ≤ K) : 1 ≤ transferCost C K :=
  (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ graphCost_one)).trans (le_max_right _ _)

theorem le_transferCost (hK : 1 ≤ K) : K ≤ transferCost C K :=
  (le_mul_of_one_le_right (zero_le_one.trans hK) (one_le_pow₀ graphCost_one)).trans
    (le_max_right _ _)

section Basic
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem physical_input (u : L2Class 2 W) {f : Hs (1/2) 2 W}
    (hf : Hs.physical half.1.le f = u) :
    (Hs.zeroEquiv 2 W).symm u = Hs.lower half.1.le f :=
  (Hs.zeroEquiv 2 W).symm_apply_eq.mpr hf.symm

theorem physical_size (u : L2Class 2 W) {f : Hs (1/2) 2 W}
    (hf : Hs.physical half.1.le f = u) :
    hSize (1/2) (𝓕 u : L2Class 2 W) = ‖f‖ₑ := by
  rw [← hf,Sharp.hSize_congr _ (Hs.fourier_physical half.1.le f),Sharp.hSize_frequency]

theorem physical_mem (u : L2Class 2 W) (hu : hSize (1/2) (𝓕 u : L2Class 2 W) < ⊤) :
    ∃ f : Hs (1/2) 2 W, Hs.physical half.1.le f = u :=
  (Hs.mem_range_physical_iff half.1.le u).mpr
    ⟨Sobolev.weighted_measurable _ (Lp.aestronglyMeasurable _),hu⟩

end Basic

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {D : Block W} {P : Small C₀ h η} (M : Models D P C)

def Supply (C₀ c C K : ℝ) (D : Block W) : Prop :=
  ∀ {h η : ℝ} (P : Small C₀ h η), h + η ≤ c →
    ∃ M : Models D P C, ∃ _ : Models D.extra P C, ChartEstimate M K

theorem positive (hK : 1 ≤ K) (hc : ChartEstimate M K) (u : L2Class 2 W)
    (hu : hSize (1/2) (𝓕 u : L2Class 2 W) < ⊤) :
    hSize (1/2) (𝓕 (M.R₀ u) : L2Class 2 (Gradient 2 W)) ≤
      ENNReal.ofReal K * hSize (1/2) (𝓕 u : L2Class 2 W) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  obtain ⟨f,hf⟩ := physical_mem u hu
  obtain ⟨v,g,he,_,_,_,_,hb⟩ := hc M.plus (Or.inl rfl) f
  have hv : Hs.physical half.1.le v = M.R₀ u := by
    rw [M.R₀_apply,physical_input u hf,he,Hs.physical_zero]
  have hl := le_trans (le_add_of_nonneg_left
    (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg)) hb
  rw [physical_size _ hv,physical_size _ hf,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (zero_le_one.trans hK)]
  exact ENNReal.ofReal_le_ofReal hl

theorem two_orders (hK : 1 ≤ K) (hc : ChartEstimate M K) :
    Besov.Half M.R₀ (transferCost C K) :=
  M.R₀_half (le_max_left _ _) (fun u hu => (positive M hK hc u hu).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_transferCost hK)) _))

theorem input {z : Area P.toPlane W} {f : Hs (1/2) 2 W} (hf : Hs.physical half.1.le f = read P z)
    {d : ℂ} (S : Shifted D P 0 1 d) :
    S.e.symm (Hs.lower half.1.le f) = S.area.symm z :=
  congrArg S.e.symm (physical_input _ hf).symm

theorem value_read {d : ℂ} (S : Shifted D P 0 1 d) (z : Area P.toPlane W) :
    Hs.physical zero_le_one (S.area.symm z) = read P (M.pivotInverse S z) := by
  rw [M.pivot_eq,Graph.write_read]

theorem gradient_read {d : ℂ} (S : Shifted D P 0 1 d) (z : Area P.toPlane W) :
    Hs.physical le_rfl (M.gradient.out (S.area.symm z)) =
      read P (D.gradient₁ P.toPlane (M.inverse S z)) := by
  rw [← M.gradient.graph_gradient,Graph.zero_read]
  rfl

end Curvature.Optical.Massive.Slice.Transfer
