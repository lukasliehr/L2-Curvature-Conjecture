import Curvature.Optical.ParallelFrame.Covariant.Growth

/-!
# A common spatial bound for both time suprema

For `st:fd096-1:frame-covariant` fix a label and maximize the sum
of the two torsion lengths on the closed interval. The resulting
bounds are measurable in the label without any choice of measurable
maximizing times.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X time slab xt)
open ParallelFrame (growth)
open RaySup (maximum maximum_ge maximum_measurable ray)
open SectionCurl.Commutator (smooth_spatial)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

local notation "D" => ClosedData.cylinder 0 s X
local notation "J" => Time.Domain.closedInterval H.d.lt

theorem rotation_continuous {v : ℝ × X → X} (hv : ContinuousOn v D) :
    ContinuousOn (fun z => H.rotation z (v z)) D := by
  have he := (smooth_spatial («J» := J) (H.frame_smooth 0)).continuousOn
  have h₀ := (H.frame_smooth 0).continuousOn
  have h₁ := (H.frame_smooth 1).continuousOn
  have hc := H.transport.commutator_metric.Γ_smooth.continuousOn
  exact (H.γ_smooth.continuousOn.clm_apply
    ((he.clm_apply hv).add ((hc.clm_apply hv).clm_apply h₀))).clm_apply h₁

theorem rotation_length_continuous : ContinuousOn (H.length H.rotationForm) D := by
  have hc (i : Fin 2) : ContinuousOn
      (fun z => H.rotation z (H.frame z.1 z.2 i) ^ 2) D :=
    (H.rotation_continuous (H.frame_smooth i).continuousOn).pow 2
  refine (continuousOn_finsetSum Finset.univ fun i _ => hc i).sqrt.congr fun z hz => ?_
  have he := H.one_length_sq hz H.rotationForm
  simp only [H.rotation_eval] at he
  exact (Real.sqrt_sq (H.length_nonneg _ _)).symm.trans (congrArg Real.sqrt he)

theorem frameDerivative_continuous : ContinuousOn H.frameDerivative D := by
  refine ((H.rotation_length_continuous.pow 2).const_mul 2).sqrt.congr fun z hz => ?_
  exact (Real.sqrt_sq (show 0 ≤ H.frameDerivative z from Real.sqrt_nonneg _)).symm.trans
    (congrArg Real.sqrt (H.derivative_sq hz))

def initialLength (x : X) := ‖H.frameDerivative (0,x)‖ₑ

def majorant (x : X) :=
  H.initialLength x + (maximum s (H.length H.zeta) x + maximum s (H.length H.kappaBar) x)

theorem initialLength_measurable : Measurable H.initialLength :=
  (RaySup.slice H.frameDerivative_continuous (left_mem_Icc.mpr H.time.1.le)).measurable.enorm

theorem majorant_measurable : Measurable H.majorant :=
  H.initialLength_measurable.add
    ((maximum_measurable H.time.1 (H.one_continuous H.smooth_zeta)).add
      (maximum_measurable H.time.1 (H.one_continuous H.smooth_kappaBar)))

theorem derivative_maximum (hR : H.RotationLaw) (y : X) :
    maximum s H.frameDerivative y ≤ ENNReal.ofReal (growth Λ) * H.majorant y := by
  let f (t : ℝ) := H.length H.zeta (t,y) + H.length H.kappaBar (t,y)
  have hc : ContinuousOn f (Icc 0 s) :=
    (RaySup.ray (H.one_continuous H.smooth_zeta) y).add (RaySup.ray (H.one_continuous H.smooth_kappaBar) y)
  obtain ⟨r,hr,hu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr H.time.1.le) hc
  have hb : 0 ≤ f r := add_nonneg (H.length_nonneg _ _) (H.length_nonneg _ _)
  have h₀ : 0 ≤ H.frameDerivative (0,y) := Real.sqrt_nonneg _
  refine iSup₂_le fun t ht => ?_
  have h := H.growth_bound hR ht y hb (fun _ hw => hu hw)
  rw [Real.enorm_of_nonneg (show 0 ≤ H.frameDerivative (t,y) from Real.sqrt_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (ParallelFrame.growth_pos H.one_le).le,ENNReal.ofReal_add h₀ hb,
    majorant,initialLength,Real.enorm_of_nonneg h₀]
  apply mul_le_mul_right
  apply add_le_add le_rfl
  unfold f
  rw [ENNReal.ofReal_add (H.length_nonneg _ _) (H.length_nonneg _ _),
    ← Real.enorm_of_nonneg (H.length_nonneg _ _),← Real.enorm_of_nonneg (H.length_nonneg _ _)]
  exact add_le_add (maximum_ge hr y _) (maximum_ge hr y _)

theorem rotation_maximum (y : X) :
    maximum s (H.length H.rotationForm) y ≤ maximum s H.frameDerivative y := by
  refine iSup₂_le fun t ht => le_trans ?_ (maximum_ge ht y _)
  rw [Real.enorm_of_nonneg (H.length_nonneg _ _),
    Real.enorm_of_nonneg (show 0 ≤ H.frameDerivative (t,y) from Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (H.rotation_le (ClosedData.mem ht))

end Curvature.Optical.BroadFace
