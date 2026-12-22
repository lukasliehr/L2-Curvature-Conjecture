import Curvature.Initial.ScalarPackets.Basic
import Curvature.Measure.Coarea.Regular

/-!
# The level measures of a scalar phase

For `st:fd085-1:leaf-amplitude`, identify the volume, induced area
and lapse used in spatial coarea with the Cartesian representatives
of the signed phase. In dimension three the free level model is
the very plane used to define the packet norms.
-/

open Filter MeasureTheory Set Manifold IsManifold Module
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Bounds.Regular
open Angular (Sphere Space)
open Inversion (Seed)
open Parabolic.Graph (Field)

local notation "I" => 𝓘(ℝ,Space)
local notation "basis" => EuclideanSpace.basisFun (Fin 3) ℝ
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field} {u : Seed} (d : Regular g u) (w : Sphere)
include d

theorem regularLevel :
    Coarea.RegularLevel (Local.ambient g) univ (fun x => u (x,w)) :=
  ⟨by simp,(d.levels w).metric,isOpen_univ,(d.levels w).smooth,(d.levels w).regular⟩

private def areaDim (s : ℝ) (n : ℕ)
    (he : IsEmbeddedSlice (V := Space) ℝ (EuclideanSpace ℝ (Fin n)) ((d.phase w).level s)) :
    Measure ((d.phase w).level s) :=
  letI := he.charted
  letI := he.manifold
  (he.smooth_metric_of_positive (d.levels w).metric).toSmoothMetric.volumeMeasure
    (EuclideanSpace.basisFun (Fin n) ℝ)

theorem coarea_area (s : ℝ) : (d.regularLevel w).area s = d.area w s := by
  have he (n : ℕ) (hn : n = 2)
      (hs : IsEmbeddedSlice (V := Space) ℝ (EuclideanSpace ℝ (Fin n)) ((d.phase w).level s)) :
      areaDim d w s n hs = d.area w s := by
    subst n
    rfl
  exact he (finrank ℝ Space - 1) (by simp [Space]) ((d.regularLevel w).embedded s)

theorem coarea_volume : (d.regularLevel w).metric.volumeMeasure basis = Continuity.dV g := by
  have hc : OpenPartialHomeomorph.refl Space ∈ maximalAtlas I ∞ Space := chart_mem_maximalAtlas 0
  have he := Coarea.map_chart_volume basis (d.regularLevel w).metric hc
  change (((d.regularLevel w).metric.volumeMeasure basis).restrict univ).map id =
    (volume.restrict (univ : Set Space)).withDensity _ at he
  rw [Measure.restrict_univ,Measure.map_id,Measure.restrict_univ] at he
  rw [he,Continuity.dV]
  apply congrArg (Measure.withDensity volume)
  funext x
  rw [Coarea.density_formula basis (d.regularLevel w).metric hc (mem_univ x),
    Temporal.Interior.coefficients_refl]
  exact congrArg (fun A : RicciCoordinates.Mat 3 => ENNReal.ofReal (√A.det))
    (RicciCoordinates.gram_form (g x))

theorem coarea_lapse (x : Space) : (d.regularLevel w).lapse x = d.a w x := by
  have he : gradient I (Local.ambient g) (fun y => u (y,w)) x =
      d.cartesian.grad (fun y => u (y,w)) x := by
    apply (d.levels w).metric.nondegenerate x
    ext v
    rw [(d.levels w).metric.gradient_pairing,mvfderiv,mfderiv_eq_fderiv]
    exact (d.cartesian.gradient_pair (mem_univ x) (fun y => u (y,w)) v).symm
  rw [Coarea.RegularLevel.lapse,LocalLevels.lapse,he]
  rfl

theorem coarea {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂Continuity.dV g) =
      ∫⁻ s : ℝ, ∫⁻ x, f x.val * ENNReal.ofReal (d.a w x.val) ∂d.area w s := by
  have he := ((d.regularLevel w).coarea basis hf).2
  rw [Measure.restrict_univ,d.coarea_volume w] at he
  simp only [d.coarea_area,d.coarea_lapse] at he
  exact he

end Curvature.Initial.Bounds.Regular
