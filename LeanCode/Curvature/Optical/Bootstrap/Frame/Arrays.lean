import Curvature.Optical.Bootstrap.Frame.Presentation
import Curvature.Optical.CutTrace

/-!
# Cartesian arrays and literal slice bounds

A continuous representative on each closed time ray converts mixed
suprema to bounds at all times. In particular these inequalities
include the actual two endpoint values.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ spatialField)
open Heat (Profiles)
open Heat.Parameter (Time)
open Heat.Plane (Mat)
open Sobolev (classicalGradient axis)
open Angular (Sphere Space)
open Planar (Geometry strip)
open ParallelFrame (boundCost)

variable {K₀ η s h t : ℝ} {p : Profiles} {C : Cutoff} {V : Type*} [NormedAddCommGroup V]

theorem slice_sup {f : PlaneEvent → V} (hs : 0 < s) (hf : ContinuousOn f (strip s))
    (ht : t ∈ Icc 0 s) :
    eLpNorm (fun x => f (t,x)) ⊤ volume ≤ eLpNorm f ⊤ (slab s) := by
  rw [← eLpNorm_norm,← eLpNorm_norm (f := f),Planar.Geometry.slab_essSup hs hf.norm]
  exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun x =>
    le_iSup₂_of_le (t,x) (ClosedData.mem ht) le_rfl)

theorem slice_mixed {f : PlaneEvent → V} (hs : 0 < s) (hf : ContinuousOn f (strip s))
    (ht : t ∈ Icc 0 s) (a : ℝ≥0∞) :
    eLpNorm (fun x => f (t,x)) a volume ≤ xt s a ⊤ f := by
  refine eLpNorm_mono_enorm fun x => ?_
  rw [enorm_eq_self,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,
    Sharp.Frame.time_essSup hs (RaySup.ray hf x).enorm]
  exact le_iSup₂_of_le t ht le_rfl

theorem gradient_continuous {F : PlaneEvent → Mat} (hs : 0 < s)
    (h : ContDiffOn ℝ ∞ F (strip s)) :
    ContinuousOn (fun z : PlaneEvent => classicalGradient (fun x => F (z.1,x)) z.2)
      (strip s) := by
  have hh := SectionCurl.Commutator.smooth_spatial («J» := Time.Domain.closedInterval hs) h
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.mpr fun i => hh.continuousOn.clm_apply (continuousOn_const (c := axis i)))

namespace Selection

variable (A : Selection C p K₀ h η s)

def gram (q : PlaneEvent) := (A.broad.P q.1).matrix q.2
def rotationList (q : PlaneEvent) : X := WithLp.toLp 2 fun i => A.broad.rotation q (axis i)

theorem gram_smooth : ContDiffOn ℝ ∞ A.gram (strip s) :=
  ParallelFrame.gram.contDiff.comp_contDiffOn A.broad.sectionData.smooth

theorem frame_smooth : ContDiffOn ℝ ∞ A.broad.frameMatrix (strip s) :=
  A.broad.evolution.matrix_smooth

theorem frameDerivative_eq (ht : t ∈ Icc 0 s) (x : X) :
    CutTrace.frameDerivative A.setting t x = ‖A.broad.frameSpatial (t,x)‖ := by
  have hd (i j k : Fin 2) :
      fderiv ℝ (fun y => CutTrace.entry A.setting i j (t,y)) x (axis k) =
        A.broad.frameSpatial (t,x) k j i := by
    rw [A.broad.frameSpatial_apply (ClosedData.mem ht)]
    exact DFunLike.congr_fun (((EuclideanSpace.proj j : X →L[ℝ] ℝ).hasFDerivAt.comp x
      (((A.broad.framed ht).smooth i).differentiable (by simp) _).hasFDerivAt).fderiv) (axis k)
  rw [CutTrace.frameDerivative_eq,← Real.sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
  congr 1
  simp only [hd,sq_abs,frobenius_norm_sq,Fin.sum_univ_two]
  ring

theorem metric_slice (ht : t ∈ Icc 0 s) :
    eLpNorm (fun x => A.broad.metricGradient (t,x)) 2 volume ≤
      xt s 2 ⊤ A.broad.metricGradient :=
  slice_mixed A.duration (gradient_continuous A.duration A.gram_smooth) ht _

theorem frame_slice (ht : t ∈ Icc 0 s) :
    eLpNorm (fun x => A.broad.frameSpatial (t,x)) 2 volume ≤
      xt s 2 ⊤ A.broad.frameSpatial :=
  slice_mixed A.duration (gradient_continuous A.duration A.frame_smooth) ht _

theorem rotation_le {q : PlaneEvent} (hq : q ∈ strip s) :
    ‖A.rotationList q‖ ≤ 2 * √(ratio K₀) * A.broad.frameDerivative q := by
  have hh : 0 ≤ A.broad.frameDerivative q := Real.sqrt_nonneg _
  refine (ParallelFrame.norm_two_le
    (by positivity : 0 ≤ A.broad.frameDerivative q * √(ratio K₀)) ?_).trans_eq (by ring)
  intro i
  exact A.broad.rotation_axis hq i

theorem rotation_continuous : ContinuousOn A.rotationList (strip s) :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.mpr fun i => A.broad.rotation_continuous
      (continuousOn_const (c := axis i)))

theorem rotation_mixed (a : ℝ≥0∞) :
    xt s a ⊤ A.rotationList ≤ ENNReal.ofReal (2*√(ratio K₀)) *
      xt s a ⊤ A.broad.frameDerivative := by
  rw [RaySup.xt_eq A.duration A.broad.frameDerivative_continuous]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
    (RaySup.maximum_measurable A.duration A.broad.frameDerivative_continuous).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [enorm_eq_self,enorm_eq_self]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (A.rotation_le (q := (t,x)) (ClosedData.mem ht))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*√(ratio K₀))]
  refine mul_le_mul_right ?_ _
  exact (Real.enorm_of_nonneg (show 0 ≤ A.broad.frameDerivative (t,x) from Real.sqrt_nonneg _)).ge.trans
    (RaySup.maximum_ge ht x _)

set_option maxHeartbeats 550000 in
theorem close (t : Time s) :
    (Massive.atTime A.setting t).deviation ≤ A.broad.uniformSize := by
  let G := Massive.atTime A.setting t
  have hm : G.matrix = fun x => A.gram (t,x) := by
    funext x
    ext i j
    change A.broad.γ (t,x) (axis i) (axis j) = (A.broad.P t).g x (axis i) (axis j)
    rw [A.broad.P_g t.property]
  change eLpNorm (fun y => G.matrix y - 1) ⊤ volume +
    eLpNorm (fun y => G.frame y - 1) ⊤ volume ≤ _
  rw [hm]
  have h₁ := slice_sup (f := fun q => A.gram q - 1) A.duration
    (A.gram_smooth.continuousOn.sub continuousOn_const) t.property
  have h₂ := slice_sup (f := fun q => A.broad.frameMatrix q - 1) A.duration
    (A.frame_smooth.continuousOn.sub continuousOn_const) t.property
  exact add_le_add (h₁.trans le_self_add) h₂

end Selection
end Curvature.Optical.Bootstrap
