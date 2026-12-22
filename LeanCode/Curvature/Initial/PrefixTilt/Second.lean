import Curvature.Initial.PrefixTilt.Length
import Curvature.Initial.Structure.Derivative.Chart

/-!
# The covariant second derivative of the normal

For `st:PI-regx:forced-strip:tilt`, lower the output slot using
the metric. Its derivative contributes the two connection terms
by compatibility. The identity chart compares the resulting
ordinary three-slot expression with the intrinsic tensor.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PrefixTilt.Model
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame invRoot length)
open SpatialBounds (thetaSize)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}
    (h : GraphExtension.Chart g k b c (plus f))
local notation "N" => LocalLevels.normal (Local.ambient g) (time c (plus f))
local notation "a" => LocalLevels.lapse (Local.ambient g) (time c (plus f))

include h

open Propagation (normalDerivative)
open LocalLevels.Data.NormalDerivatives (lowerNormal secondDerivative)
local notation "L" => Propagation.normalDerivative c g (plus f)

def two (c : ℝ) (g : Field) (f : Label → ℝ) (x v z : Ambient) :=
  fderiv ℝ (Propagation.normalDerivative c g f) x v z +
    Chart.christoffel (field g) x v (Propagation.normalDerivative c g f x z) -
    Propagation.normalDerivative c g f x (Chart.christoffel (field g) x v z)

theorem first_smooth : ContDiffOn ℝ ∞ L (U c (plus f)) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  have hd := h.smooth_normal.fderiv_of_isOpen h.open_U (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))
  exact (hd.clm_apply (contDiffOn_const (c := v))).add
    (((Propagation.connection_smooth h).clm_apply (contDiffOn_const (c := v))).clm_apply h.smooth_normal)

theorem form_derivative (hx : x ∈ U c (plus f))
    {B : BilinearField I Ambient} {F : Ambient → Chart.Form Ambient}
    (hd : DifferentiableAt ℝ F x) (he : ∀ y ∈ U c (plus f), ∀ v w : Ambient, B y v w = F y v w)
    (u v z : Ambient) :
    Tensor.evaluate Fin.elim0 ![u,v,z] (secondDerivative (level h) B x) =
      Chart.formD (field g) F x u v z := by
  let χ := OpenPartialHomeomorph.refl Ambient
  have hb : coefficients χ B =ᶠ[𝓝 x] F := by
    filter_upwards [h.open_U.eventually_mem hx] with y hy
    ext r t
    change B y (mfderiv I I (id : Ambient → Ambient) y r)
      (mfderiv I I (id : Ambient → Ambient) y t) = _
    rw [mfderiv_id]
    exact he y hy _ _
  have hk : DifferentiableAt ℝ (coefficients χ B) x := hd.congr_of_eventuallyEq hb
  have hm (r : Ambient) : Tensor.modelDirection Ambient x r = r := by
    change mfderiv I I (id : Ambient → Ambient) x r = _
    rw [mfderiv_id]
    rfl
  have hh := LocalLevels.Derivative.form_derivative (finBasis ℝ Ambient)
    (level h).metric.toSmoothMetric x (k := B) hk u v z
  rw [hm,hm,hm] at hh
  refine hh.trans ?_
  change Chart.formD (coefficients χ (Local.ambient g)) (coefficients χ B) x u v z = _
  rw [Temporal.Interior.coefficients_refl,Chart.formD_apply hk,Chart.formD_apply hd,
    hb.fderiv_eq,hb.eq_of_nhds]

theorem theta_derivative (hx : x ∈ U c (plus f)) (u v z : Ambient) :
    Tensor.evaluate Fin.elim0 ![u,v,z] (secondDerivative (level h) (level h).theta x) =
      Propagation.derivativeShape c g (plus f) x u v z := by
  have hd := ((Propagation.shape_smooth h).contDiffAt (h.open_U.mem_nhds hx)).differentiableAt
    (by simp)
  rw [form_derivative h hx (B := (level h).theta) hd (fun _ hy => theta_eq h hy)]
  unfold Propagation.derivativeShape
  rw [Chart.formD_apply hd]

theorem lowered_derivative (hx : x ∈ U c (plus f)) (u v z : Ambient) :
    Tensor.evaluate Fin.elim0 ![u,v,z] (secondDerivative (level h) (lowerNormal (level h)) x) =
      form (g x) (two c g (plus f) x u v) z := by
  let F := fun y => (field g y).comp (L y)
  have hd := ((first_smooth h).contDiffAt (h.open_U.mem_nhds hx)).differentiableAt (by simp)
  have hg := (Local.of_radius h.prepared.toData).patch.chart
  have hg' := (hg.smooth.contDiffAt (univ_mem (f := 𝓝 x))).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ F x := hg'.clm_comp hd
  have he (y) (hy : y ∈ U c (plus f)) (r t : Ambient) :
      lowerNormal (level h) y r t = F y r t := by
    rw [lowerNormal,ContinuousLinearMap.comp_apply,normal_derivative h hy]
    rfl
  rw [form_derivative h hx hf he,Chart.formD_apply hf]
  have hl := Chart.hasFDerivAt_eval (hg'.hasFDerivAt.clm_apply
    (Chart.hasFDerivAt_eval hd.hasFDerivAt v)) z
  have hr := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hf.hasFDerivAt v) z
  have eq : fderiv ℝ F x u v z = field g x (fderiv ℝ L x u v) z +
      fderiv ℝ (field g) x u (L x v) z := DFunLike.congr_fun (hr.unique hl) u
  rw [eq,hg.compatible (mem_univ x)]
  unfold F two
  simp only [ContinuousLinearMap.comp_apply,map_add,map_sub,add_apply,sub_apply,field]
  abel

end Curvature.Initial.PrefixTilt.Model
