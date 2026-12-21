import Curvature.Registration.Terminal
import Curvature.Einstein.Cap.Local.Orientation
import Curvature.Geometry.Bochner.Manifold
import Curvature.Geometry.OpenConnection

/-!
# The reference spacetime and its coordinates

Condition (E2) of `st:registration:reference-setting`. The manifold
is boundaryless, with a chart into the four-dimensional model. Its
metric in this chart is the actual pullback by the inverse map.
Only the open negative-time part carries a vacuum hypothesis.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Scalar (Target)
open Sobolev (axis)
open Atlas (differential coefficients)

local notation "I" => 𝓘(ℝ,Target)

structure Reference (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Target M] [IsManifold I ∞ M] where
  g : BilinearField I M
  metric : IsLorentzian I g
  o : DivCurl.TimeOrientation I g
  y : OpenPartialHomeomorph M Target
  chart : y ∈ maximalAtlas I ∞ M
  future : ∀ p, ∀ hp : p ∈ y.source, o.future p ((differential chart hp).symm (axis 0))
  space : ∀ x ∈ y.target, ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < coefficients y g x w w
  vacuum : ∀ x ∈ y.target, x 0 < 0 → Chart.ricci (coefficients y g) x = 0

namespace Reference

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Target M] [IsManifold I ∞ M]
    (R : Reference M) {p : M} {x : Target}

omit [T2Space M] [SecondCountableTopology M] in
theorem chart_iff (y : OpenPartialHomeomorph M Target) :
    y ∈ maximalAtlas I ∞ M ↔
      ContMDiffOn I I ∞ y y.source ∧ ContMDiffOn I I ∞ y.symm y.target :=
  IsManifold.mem_maximalAtlas_iff_contMDiffOn y

abbrev V : Set Target := R.y.target

def G : Target → Chart.Form Target := coefficients R.y R.g

def τ (p : M) : ℝ := R.y p 0

def Future (x w : Target) : Prop :=
  R.o.future (R.y.symm x) (mfderiv I I R.y.symm x w)

theorem smooth : ContMDiffOn I I ∞ R.y R.y.source :=
  (chart_iff R.y).mp R.chart |>.1

theorem inverse_smooth : ContMDiffOn I I ∞ R.y.symm R.V :=
  (chart_iff R.y).mp R.chart |>.2

theorem isMetricOn : Chart.IsMetricOn R.G R.V := R.metric.toSmoothMetric.chart_metric R.chart

theorem G_smooth : ContDiffOn ℝ ∞ R.G R.V := R.isMetricOn.smooth

theorem V_open : IsOpen R.V := R.y.open_target

theorem G_apply (hp : p ∈ R.y.source) (u v : Target) :
    R.G (R.y p) u v =
      R.g p ((differential R.chart hp).symm u) ((differential R.chart hp).symm v) :=
  Atlas.coefficients_apply R.chart hp R.g _ _

theorem isometry (hp : p ∈ R.y.source) (u v : TangentSpace I p) :
    R.G (R.y p) (mfderiv I I R.y p u) (mfderiv I I R.y p v) = R.g p u v := by
  rw [R.G_apply hp,← Atlas.differential_apply R.chart hp,← Atlas.differential_apply R.chart hp,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem frame (x : Target) (hx : x ∈ R.V) :
    ∃ b : Basis (Fin 4) ℝ Target, Observer.LorentzFrame (R.G x).toBilinForm b 0 := by
  obtain ⟨p,hp,rfl⟩ := R.y.surjOn hx
  exact Terminal.frame_of_isometry R.metric ⟨differential R.chart hp,rfl⟩ (R.isometry hp)

theorem τ_smooth : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ R.τ R.y.source :=
  (EuclideanSpace.proj 0 : Target →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn R.smooth

theorem dτ (hp : p ∈ R.y.source) (u : TangentSpace I p) :
    mvfderiv I R.τ p u = differential R.chart hp u 0 := by
  let L : Target →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd := ((contMDiffAt_of_mem_maximalAtlas R.chart hp).mdifferentiableAt (by simp))
  have hl := L.differentiableAt.mdifferentiableAt (x := R.y p)
  have he := mfderiv_comp p hl hd
  rw [mfderiv_eq_fderiv,L.fderiv] at he
  exact DFunLike.congr_fun he u

theorem spacelike (hp : p ∈ R.y.source) {u : TangentSpace I p}
    (hu : mvfderiv I R.τ p u = 0) (hn : u ≠ 0) : 0 < R.g p u u := by
  rw [← R.isometry hp]
  exact R.space _ (R.y.map_source hp) _ ((R.dτ hp u).symm.trans hu)
    ((map_ne_zero_iff _ (differential R.chart hp).injective).mpr hn)

theorem Future_chart (hp : p ∈ R.y.source) (w : Target) :
    R.Future (R.y p) w ↔ R.o.future p ((differential R.chart hp).symm w) := by
  unfold Future
  rw [R.y.left_inv hp]
  rfl

theorem time_future (hx : x ∈ R.V) : R.Future x (axis 0) := by
  obtain ⟨p,hp,rfl⟩ := R.y.surjOn hx
  exact (R.Future_chart hp _).mpr (R.future p hp)

theorem future_iff_time (hx : x ∈ R.V) (w : Target) :
    R.Future x w ↔ R.G x w w < 0 ∧ R.G x w (axis 0) < 0 := by
  obtain ⟨p,hp,rfl⟩ := R.y.surjOn hx
  rw [R.Future_chart hp,R.G_apply hp,R.G_apply hp]
  exact DivCurl.TimeOrientation.future_iff_reference R.metric (R.future p hp) _

theorem time_timelike (hx : x ∈ R.V) : R.G x (axis 0) (axis 0) < 0 :=
  ((R.future_iff_time hx _).mp (R.time_future hx)).1

theorem ricci (hx : x ∈ R.V) (ht : x 0 < 0) : Chart.ricci R.G x = 0 :=
  R.vacuum x hx ht

theorem ricciValue (hp : p ∈ R.y.source) (ht : R.τ p < 0) (u v : TangentSpace I p) :
    R.metric.toSmoothMetric.ricciValue p u v = 0 := by
  rw [Bochner.ricci_inChart R.metric.toSmoothMetric R.chart hp,
    R.vacuum _ (R.y.map_source hp) ht]
  rfl

end Reference
end Curvature.Registration
