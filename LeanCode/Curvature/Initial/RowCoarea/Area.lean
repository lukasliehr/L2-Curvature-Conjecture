import Curvature.Initial.RowCoarea.Lift

/-!
# Equality of the two induced area measures

In every cap patch the derivative of the parametrization followed
by the inclusion is its Cartesian differential. Therefore the
induced form has exactly the Gram matrix defining the patch density.
Uniqueness gives the equality on each level, including empty ones.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowCoarea
open Angular (Sphere Space)
open Parabolic.Graph (Plane)
open StructuredSymbol (Pair)
open DiagonalCaps (Patch Geometry levelArea_unique)
open RowFields (regular)
local notation "I" => 𝓘(ℝ,Space)
local notation "J" => 𝓘(ℝ,Plane)
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair) (w : Sphere) (s : ℝ)
local notation "D" => Bounds.Regular.levels (regular P) w
local notation "L" => LocalLevels.level univ (fun x => P.G.u (x,w)) s
local notation "B" => LocalLevels.Data.embedded D s

variable (A : Patch (P.G.phase w) s)

theorem column {y : Plane} (hy : y ∈ A.domain) (v : Plane) :
    letI := (B).charted
    (D).incl s ((coordinates P w s A).toFun y) ((coordinates P w s A).paramD y v) =
      fderiv ℝ A.spatial y v := by
  letI := (B).charted
  letI := (B).manifold
  have hc := (coordinates P w s A).parametrization
  have hd := (hc.contMDiffAt (A.domain_open.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hi := (B).inclusion_smooth.mdifferentiable (by simp) (A.chart y)
  have he := mfderiv_comp y hi hd
  rw [mfderiv_eq_fderiv] at he
  rw [MetricCoordinates.paramD,mfderivWithin_of_mem_nhds (show (coordinates P w s A).source ∈ 𝓝 y from A.domain_open.mem_nhds hy)]
  exact DFunLike.congr_fun he.symm v

theorem form_eq {y : Plane} (hy : y ∈ A.domain) :
    letI := (B).charted
    (coordinates P w s A).form ((D).gamma s) y = A.metric y := by
  letI := (B).charted
  letI := (B).manifold
  ext v z
  rw [MetricCoordinates.form_apply,LocalLevels.Data.gamma,(D).restrict_apply,
    column P w s A hy,column P w s A hy]
  rfl

theorem chart_measure {V : Set L} (hV : MeasurableSet V) (hs : V ⊆ A.image) :
    (regular P).area w s V =
      ∫⁻ y in (fun x : L => A.coord x.val) '' V, ENNReal.ofReal (A.density y) := by
  letI := (B).charted
  letI := (B).manifold
  have hh := ((D).riemannian s).toSmoothMetric.volumeMeasure_chart basis
    (coordinates P w s A) hV hs
  have hm := A.weighted.patch_measurable hV
  rw [A.weighted.patch_eq_image hs] at hm
  refine hh.trans (setLIntegral_congr_fun hm ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact congrArg (fun Q => ENNReal.ofReal (metricDensity basis Q))
    (form_eq P w s A (A.maps_back x (hs hx)))

theorem area : (regular P).area w s = P.G.area w s :=
  levelArea_unique (p := P.G.phase w) (s := s) _ fun A _ hV hs => chart_measure P w s A hV hs

end Curvature.Initial.RowCoarea
