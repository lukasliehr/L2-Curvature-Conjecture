import Curvature.Initial.Inversion.Integrals.Phase
import Curvature.Initial.Double.Trace
import Curvature.Initial.Double.Tangent
import Curvature.Initial.LocalLevels
import Curvature.Initial.Local.Ambient
import Curvature.Initial.Coercivity.Setting.Length

/-!
# Global regular phases

Definitions 66.1(2),(3),(6) and 66.4, `st:initial-bounds:setting` and
`st:fd089-2:graphs`. The plane, gradient, projection and extended second
form are the Cartesian constructions of Definition 62.1. The surface
measure comes from the actual metric of the embedded level.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Phase

variable {M : Metric} (p : Phase M) {x : Parabolic.Graph.Ambient}
    (hx : x ∈ M.Ω)
include hx

theorem normal_orthogonal (v : Parabolic.Graph.Ambient) :
    M.dot x (M.nabla p.N x v) (p.N x) = 0 := by
  have hd := (p.normal_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  have he : (fun y => M.dot y (p.N y) (p.N y)) =ᶠ[𝓝 x] fun _ => 1 :=
    (M.open_set.eventually_mem hx).mono fun _ hy => p.unit hy
  have ht := M.vector_compatible hx hd hd v
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply,M.symmetric hx (p.N x)] at ht
  linarith

theorem div_theta : M.div p.N x = M.trace x (p.theta x) := by
  have hr : (M.raise x (p.theta x)).toLinearMap = (M.nabla p.N x).toLinearMap -
      (M.dot x (p.N x)).toLinearMap.smulRight (p.alpha x) := by
    apply LinearMap.ext
    intro v
    change M.raise x (p.theta x) v =
      M.nabla p.N x v - M.dot x (p.N x) v • M.nabla p.N x (p.N x)
    rw [← map_smul,← map_sub,← project_apply]
    apply (M.invertible hx).injective
    apply ContinuousLinearMap.ext
    intro w
    rw [M.musical hx,p.theta_apply,p.project_apply x w,map_sub,map_smul,
      p.normal_orthogonal hx,smul_zero,sub_zero]
  rw [M.div_trace,Metric.trace,Chart.traceL_apply,Chart.traceL_apply,hr,map_sub,
    LinearMap.trace_smulRight,ContinuousLinearMap.coe_coe,alpha,M.symmetric hx (p.N x),
    p.normal_orthogonal hx,sub_zero]

end Curvature.Initial.Double.Phase

namespace Curvature.Initial.Bounds
open Inversion (X Seed)
open Angular (Sphere)
open Parabolic.Graph (Field)
local notation "A" => (ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2))

structure Regular (g : Field) (u : Seed) : Prop where
  metric : Inversion.Metric g
  smooth : ContMDiff A 𝓘(ℝ,ℝ) ∞ u
  regular : ∀ x w, Optical.Dx u w x ≠ 0

def deviation (u : Seed) := u - Inversion.flat

def Φ (u : Seed) (w : Sphere) (x : X) :=
  u (x,w) • w.val + (Coercivity.gradient (fun z => u (x,z)) w).val

namespace Regular
variable {g : Field} {u : Seed} (d : Regular g u) (w : Sphere)

def cartesian : Double.Metric :=
  ⟨univ,g,isOpen_univ,(d.metric.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn,
    fun x _ => d.metric.positive x⟩

include d in
theorem spatial : ContDiff ℝ ∞ (fun x => u (x,w)) :=
  (d.smooth.comp (contMDiff_id.prodMk contMDiff_const)).contDiff

include d in
theorem angular (x : X) : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun z => u (x,z)) :=
  d.smooth.comp (contMDiff_const.prodMk contMDiff_id)

def phase : Double.Phase d.cartesian where
  u x := u (x,w)
  regular := ((d.spatial w).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3)).contDiffOn
  nonzero x hx := by
    intro he
    apply d.regular x w
    apply ContinuousLinearMap.ext
    intro v
    rw [Optical.Dx,← d.cartesian.gradient_pair hx,he,map_zero,zero_apply]

abbrev a (x : X) := (d.phase w).a x
abbrev N (x : X) := (d.phase w).N x
abbrev project (x : X) := (d.phase w).project x
abbrev theta (x : X) := (d.phase w).theta x
abbrev tangential (f : X → ℝ) (x : X) := (d.phase w).leafGrad f x
def normal (f : X → ℝ) (x : X) := fderiv ℝ f x (d.N w x)
def H (x : X) := d.cartesian.div (d.N w) x

theorem normal_coordinates (f : X → ℝ) (x : X) :
    d.normal w f x = ∑ j, d.N w x j * fderiv ℝ f x (Sobolev.axis j) := by
  unfold normal
  conv_lhs => rw [← Sobolev.sum_coord_axis (d.N w x)]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem trace (x : X) :
    d.H w x = d.cartesian.trace x (d.theta w x) := (d.phase w).div_theta (mem_univ x)

theorem trace_orthonormal (x : X) (b : Module.Basis (Fin 2) ℝ ((d.phase w).plane x))
    (hb : Observer.OrthoFrame ((d.phase w).induced x) b) :
    d.H w x = ∑ i, d.cartesian.dot x (d.cartesian.nabla (d.N w) x (b i).val) (b i).val :=
  (d.trace w x).trans ((d.phase w).trace_orthonormal (mem_univ x) b hb)

include d in
theorem levels : LocalLevels.Data (Local.ambient g) univ (fun x => u (x,w)) := by
  have hd : Local.SmoothData g g := ⟨d.metric.smooth,d.metric.smooth,d.metric.positive,
    fun x => Matrix.isHermitian_iff_isSymm.mp (d.metric.positive x).isHermitian⟩
  refine ⟨by simp,hd.riemannian,isOpen_univ,(d.spatial w).contMDiff.contMDiffOn,?_⟩
  intro x _ he
  apply d.regular x w
  rw [mvfderiv,mfderiv_eq_fderiv] at he
  exact he

def area (s : ℝ) : Measure ((d.phase w).level s) :=
  letI := ((d.levels w).embedded s).charted
  letI := ((d.levels w).embedded s).manifold
  ((d.levels w).riemannian s).toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ)

def leafNorm {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (F : X → E) :=
  ⨆ s : ℝ, eLpNorm (fun x => F x.val) p (d.area w s)

abbrev leafL2 {E : Type*} [NormedAddCommGroup E] (F : X × Sphere → E) :=
  d.leafNorm w 2 (fun x => F (x,w))

end Regular
end Curvature.Initial.Bounds
