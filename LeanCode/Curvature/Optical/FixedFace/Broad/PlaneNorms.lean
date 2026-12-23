import Curvature.Optical.AngularGeometry.MixedNorms
import Curvature.Optical.FixedFace.Broad.Inputs
import Curvature.Optical.PlaneEnergy.Mixed

/-!
# The five norms of a face as norms of magnitudes

For `st:fd114-1:face`. In the transported chart the measure `n dt dA_t` has the density `n J_t` for
`dt dy`. The norms `S`, `Q`, `‖·‖₂`, `‖·‖₄` and `‖·‖_∞` of the length of a smooth field are its
energy norms, since the essential suprema of continuous functions are suprema.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open AngularGeometry (ChartNorm power_two power_four timeSquare_eq)
open Planar (Base strip)
open Sharp (X)
open Sharp.Frame (SlabField Smooth)

variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ}

/-- The density `J_t n` of `n dt dA_t` for the measure `dt dy`. -/
def weight (z : Base) : ℝ := H.J z * H.n z

theorem J_pos (z : Base) : 0 < H.J z := (H.P z.1).density_pos z.2

theorem J_continuousOn : ContinuousOn H.J (strip s) :=
  (Sharp.Frame.density_smooth H.P H.metric).continuousOn

theorem weighted_eq : AngularGeometry.weighted s H.weight = H.ν := by
  have hm : MeasurableSet (strip s) := measurableSet_Icc.prod .univ
  have h {f : Base → ℝ} (hf : ContinuousOn f (strip s)) :
      AEMeasurable (fun z => ENNReal.ofReal (f z)) (Sharp.slab s) := by
    rw [WeightedSlab.slab_eq]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hf).aemeasurable hm
  have he : (fun z => ENNReal.ofReal (H.weight z)) =
      (fun z => ENNReal.ofReal (H.J z)) * fun z => ENNReal.ofReal (H.n z) :=
    funext fun z => ENNReal.ofReal_mul (H.J_pos z).le
  rw [AngularGeometry.weighted,he,withDensity_mul₀ (h H.J_continuousOn) (h H.smooth.continuousOn)]
  rfl

theorem extended_norm {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℝ}
    (hf : ∀ x, 0 ≤ f x) (p : ℝ≥0∞) :
    eLpNorm (fun x => ENNReal.ofReal (f x)) p μ = eLpNorm f p μ :=
  eLpNorm_congr_enorm_ae (.of_forall fun x => by
    rw [enorm_eq_self,Real.enorm_eq_ofReal (hf x)])

theorem length_nonneg (F : SlabField 0 r) (z : Base) : 0 ≤ H.length F z :=
  Real.sqrt_nonneg _

/-- The magnitude of a field on the face. -/
def extended (F : SlabField 0 r) (z : Base) : ℝ≥0∞ := ENNReal.ofReal (H.length F z)

theorem eval_S {F : SlabField 0 r} (hF : Smooth s F) :
    ChartNorm.S.eval s H.weight (H.extended F) = H.S F := by
  rw [← H.essentialS_eq hF,ChartNorm.eval,power_two]
  rfl

theorem eval_Q {F : SlabField 0 r} (hF : Smooth s F) :
    ChartNorm.Q.eval s H.weight (H.extended F) = H.Q F := by
  rw [← H.essentialQ_eq hF,ChartNorm.eval,essentialQ]
  refine congrArg (essSup · volume) (funext fun y => ?_)
  rw [timeSquare_eq]
  exact extended_norm (fun t => H.length_nonneg F (t,y)) 2

theorem eval_two (F : SlabField 0 r) :
    ChartNorm.two.eval s H.weight (H.extended F) = H.bulk F 2 := by
  rw [ChartNorm.eval,power_two,H.weighted_eq]
  exact extended_norm (H.length_nonneg F) 2

theorem eval_four (F : SlabField 0 r) :
    ChartNorm.four.eval s H.weight (H.extended F) = H.bulk F 4 := by
  rw [ChartNorm.eval,power_four,H.weighted_eq]
  exact extended_norm (H.length_nonneg F) 4

theorem eval_top (F : SlabField 0 r) :
    ChartNorm.top.eval s H.weight (H.extended F) = H.bulk F ⊤ := by
  rw [ChartNorm.eval,H.weighted_eq,← extended_norm_top]
  exact extended_norm (H.length_nonneg F) ⊤

end Curvature.Optical.PlaneEnergy
