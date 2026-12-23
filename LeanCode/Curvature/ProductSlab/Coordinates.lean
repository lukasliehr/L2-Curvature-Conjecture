import Curvature.Connection.Setting.Scalar
import Curvature.ProductSlab.SliceNorms
import Curvature.ProductSlab.Slices

/-!
# Coordinate fields and slice metrics on the interval product

For `st:fd156-1:product`. The fields with constant components in `ℝ × ℝ³` are smooth up to the
time faces, because the product charts are affine in time. Hence the metrics of the slices, their
densities and the slice derivatives of smooth scalars are jointly smooth in time and position.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

variable {J : Time.Domain}

/-- The field on the product with constant components in `ℝ × ℝ³`. -/
def coordinate (w : Event) (q : J × Space) : TangentSpace A q := (dι q).inverse w

theorem dι_coordinate (w : Event) (q : J × Space) : dι q (coordinate w q) = w :=
  (incl_invertible q).self_apply_inverse w

theorem coordinate_dι (q : J × Space) (v : TangentSpace A q) : coordinate (dι q v) q = v :=
  (incl_invertible q).inverse_apply_self v

theorem slice_coordinate (r : J) (x v : Space) :
    mfderiv S₃ A (slice r) x v = coordinate (0,v) (slice r x) :=
  (incl_invertible (slice r x)).injective ((slice_deriv r x v).trans (dι_coordinate _ _).symm)

theorem coordinate_smooth (w : Event) :
    SmoothField A (coordinate w : ∀ q : J × Space, TangentSpace A q) := by
  intro q a hq
  have hd : ContDiff ℝ ∞ (fderiv ℝ (bwd a)) := (bwd_smooth a).fderiv_right (m := ∞) (by simp)
  have hi : ContDiff ℝ ∞ fun y => (fderiv ℝ (bwd a) y).inverse := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    obtain ⟨e,h⟩ := bwd_invertible a y
    exact (h ▸ contDiffAt_map_inverse e).comp y hd.contDiffAt
  refine ⟨fun y => (fderiv ℝ (bwd a) y).inverse w,univ,isOpen_univ,mem_univ _,
    (hi.clm_apply contDiff_const).contDiffOn,?_⟩
  rintro y ⟨hy,-⟩
  obtain ⟨p,hp,rfl⟩ := (extChartAt A a).surjOn hy
  dsimp only
  rw [vectorEntry_apply hp]
  refine (congrArg (fderiv ℝ (bwd a) (extChartAt A a p)).inverse ?_).trans
    ((bwd_invertible a _).inverse_apply_self _)
  have h := dι_coordinate w p
  rw [incl_deriv hp] at h
  exact h.symm

variable {G : BilinearField A (J × Space)} {f : J × Space → ℝ}

theorem slice_pair (r : J) (x v w : Space) : inducedField S₃ A (slice r) G x v w =
    G (slice r x) (coordinate (0,v) (slice r x)) (coordinate (0,w) (slice r x)) := by
  rw [inducedField_apply,slice_coordinate,slice_coordinate]

/-- The components of the slice metrics are smooth on the product. -/
theorem slice_pair_smooth (hG : SmoothMetric A G) (v w : Space) :
    SmoothScalar A fun q : J × Space => inducedField S₃ A (slice q.1) G q.2 v w := by
  have h := hG.smooth_pair (coordinate_smooth (0,v)) (coordinate_smooth (0,w))
  exact (funext fun q : J × Space => slice_pair (G := G) q.1 q.2 v w) ▸ h

theorem slice_form (hG : SmoothMetric A G) : Continuous fun z : J × Space =>
    CoordinateDensity.form (d := 3) (inducedField S₃ A (slice z.1) G) z.2 :=
  continuous_clm_apply.mpr fun v => continuous_clm_apply.mpr fun w =>
    (Coarea.scalar_contMDiff (slice_pair_smooth hG v w)).continuous

theorem slice_scalar (hf : SmoothScalar A f) (r : J) :
    ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ fun x => f (slice r x) :=
  (Coarea.scalar_contMDiff hf).comp (slice_smooth r)

theorem slice_scalar_deriv (hf : SmoothScalar A f) (r : J) (x v : Space) :
    mvfderiv S₃ (fun x => f (slice r x)) x v =
      mvfderiv A f (slice r x) (coordinate (0,v) (slice r x)) := by
  rw [← slice_coordinate]
  exact mfderiv_comp_apply x (hf.mdifferentiable _) ((slice_smooth r).mdifferentiable (by simp) x) v

/-- The density of the slice metrics on the product. -/
def sliceDensity (G : BilinearField A (J × Space)) (q : J × Space) : ℝ :=
  CoordinateDensity.density (d := 3) (inducedField S₃ A (slice q.1) G) q.2

theorem sliceDensity_continuous (hG : SmoothMetric A G) : Continuous (sliceDensity G) := by
  refine Real.continuous_sqrt.comp ?_
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact ((slice_form hG).clm_apply continuous_const).clm_apply continuous_const

theorem sliceDensity_pos (hG : ∀ r, IsRiemannian S₃ (inducedField S₃ A (slice r) G))
    (q : J × Space) : 0 < sliceDensity G q := by
  rw [sliceDensity,CoordinateDensity.density_eq (hG q.1)]
  exact metricDensity_pos _ ((hG q.1).toSmoothMetric.invertible q.2)

/-- The Riemannian volume of a slice in its coordinates. -/
theorem slice_measure {r : J} (h : IsRiemannian S₃ (inducedField S₃ A (slice r) G)) :
    h.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) =
      volume.withDensity fun x => ENNReal.ofReal (sliceDensity G (r,x)) :=
  CoordinateDensity.volume_eq (d := 3) h

end Curvature.ProductSlab
