import Curvature.Registration.Reference.Field
import Curvature.Einstein.CanonicalWave.Slice

/-!
# Second form on the reference levels

The coordinate bilinear form agrees with the negative ambient
covariant derivative paired against a tangent vector. Pulling it
back by an arbitrary smooth level parametrization gives the
hypersurface second form with the prescribed normal.

See `st:registration:reference-setting`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Reference

open Scalar (Target)
open Harmonic (X)
open Atlas (differential)
open Einstein (point spacePart)

local notation "I" => 𝓘(ℝ,Target)
local notation "S" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Target M] [IsManifold I ∞ M]
    (R : Reference M) {p : M} {x : Target}

/-- The ambient bilinear representative, to be restricted to the tangent
spaces of the desired time level. -/
def k : BilinearField I M := fun p =>
  -((R.g p).comp (R.metric.toSmoothMetric.vectorDerivative R.T p))

theorem k_apply (p : M) (u v : TangentSpace I p) :
    R.k p u v = -R.g p (R.metric.toSmoothMetric.vectorDerivative R.T p u) v := rfl

def K (x : Target) : Chart.Form Target :=
  -((R.G x).comp (fderiv ℝ R.ν x + Chart.christoffel R.G x (R.ν x)))

theorem K_apply (hx : x ∈ R.V) (u v : Target) :
    R.K x u v =
      -R.G x (fderiv ℝ R.ν x u + Chart.christoffel R.G x u (R.ν x)) v := by
  rw [R.isMetricOn.christoffel_symm hx u]
  rfl

theorem K_smooth : ContDiffOn ℝ ∞ R.K R.V :=
  (R.G_smooth.clm_comp ((R.ν_smooth.fderiv_of_isOpen R.V_open (m := ∞) (by simp)).add
    (R.isMetricOn.smooth_christoffel.clm_apply R.ν_smooth))).neg

theorem k_inChart (hp : p ∈ R.y.source) (u v : TangentSpace I p) :
    R.k p u v = R.K (R.y p) (differential R.chart hp u) (differential R.chart hp v) := by
  rw [R.k_apply,← R.isometry hp,← Atlas.differential_apply R.chart hp,
    R.T_derivative hp,R.K_apply (R.y.map_source hp)]
  rfl

theorem K_pullback (hx : x ∈ R.V) (u v : Target) :
    R.K x u v = R.k (R.y.symm x) (mfderiv I I R.y.symm x u) (mfderiv I I R.y.symm x v) := by
  obtain ⟨p,hp,rfl⟩ := R.y.surjOn hx
  rw [R.y.left_inv hp,R.k_inChart hp]
  change _ = R.K (R.y p)
    (differential R.chart hp ((differential R.chart hp).symm u))
    (differential R.chart hp ((differential R.chart hp).symm v))
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem k_smooth : ContDiffOn ℝ ∞ (Atlas.coefficients R.y R.k) R.V :=
  R.K_smooth.congr fun _ hx =>
    ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => (R.K_pullback hx u v).symm

section Pullback

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] {j : N → M} {q : N}

theorem second_pullback (hj : MDifferentiableAt S I j q) (hq : j q ∈ R.y.source)
    (u v : TangentSpace S q) :
    Hypersurface.secondForm S I R.metric.toSmoothMetric j (fun z => R.T (j z)) q u v =
      R.k (j q) (mfderiv S I j q u) (mfderiv S I j q v) := by
  obtain ⟨Y,U,hY⟩ := R.T_representative hq
  rw [Hypersurface.secondForm_apply,R.metric.toSmoothMetric.derivativeAlong_local hj hY,
    R.k_apply]

theorem second_coords (hj : MDifferentiableAt S I j q) (hq : j q ∈ R.y.source)
    (u v : TangentSpace S q) :
    Hypersurface.secondForm S I R.metric.toSmoothMetric j (fun z => R.T (j z)) q u v =
      R.K (R.y (j q)) (mfderiv S I (R.y ∘ j) q u) (mfderiv S I (R.y ∘ j) q v) := by
  rw [R.second_pullback hj hq,R.k_inChart hq,mfderiv_comp q
    ((contMDiffAt_of_mem_maximalAtlas R.chart hq).mdifferentiableAt (by simp)) hj]
  rfl

end Pullback

/-- Spatial labels on the zero level in the reference chart. -/
def zeroDomain : Set X := point 0 ⁻¹' R.V

def zeroLevel (x : X) : M := R.y.symm (point 0 x)

theorem zeroDomain_open : IsOpen R.zeroDomain :=
  R.V_open.preimage Einstein.CanonicalData.sliceIn.continuous

variable {z : X}

theorem zeroLevel_source (hz : z ∈ R.zeroDomain) : R.zeroLevel z ∈ R.y.source :=
  R.y.map_target hz

theorem zeroLevel_chart (hz : z ∈ R.zeroDomain) : R.y (R.zeroLevel z) = point 0 z :=
  R.y.right_inv hz

theorem zeroLevel_time (hz : z ∈ R.zeroDomain) : R.τ (R.zeroLevel z) = 0 := by
  rw [τ,R.zeroLevel_chart hz,Einstein.point_time]

theorem zeroLevel_image : R.zeroLevel '' R.zeroDomain = {p | p ∈ R.y.source ∧ R.τ p = 0} := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨R.zeroLevel_source hz,R.zeroLevel_time hz⟩
  · rintro ⟨hp,ht⟩
    have he : point 0 (spacePart (R.y p)) = R.y p := by
      rw [← show R.y p 0 = 0 from ht,Einstein.point_spacePart]
    refine ⟨spacePart (R.y p),?_,?_⟩
    · rw [zeroDomain,mem_preimage,he]
      exact R.y.map_source hp
    · rw [zeroLevel,he,R.y.left_inv hp]

theorem zeroLevel_smooth : ContMDiffOn S I ∞ R.zeroLevel R.zeroDomain :=
  R.inverse_smooth.comp Einstein.CanonicalData.slice_smooth.contMDiff.contMDiffOn
    (mapsTo_preimage _ _)

theorem zeroLevel_deriv (hz : z ∈ R.zeroDomain) (u : X) :
    mfderiv S I R.zeroLevel z u = mfderiv I I R.y.symm (point 0 z) (point 0 u) := by
  let L := Einstein.CanonicalData.sliceIn
  change mfderiv S I (R.y.symm ∘ L) z u = _
  rw [mfderiv_comp (f := ⇑L) _ ((contMDiffAt_symm_of_mem_maximalAtlas R.chart hz).mdifferentiableAt
    (by simp)) L.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,L.fderiv]
  rfl

theorem zeroLevel_second (hz : z ∈ R.zeroDomain) (u v : X) :
    Hypersurface.secondForm S I R.metric.toSmoothMetric R.zeroLevel
      (fun z => R.T (R.zeroLevel z)) z u v = R.K (point 0 z) (point 0 u) (point 0 v) := by
  have hd := (R.zeroLevel_smooth.contMDiffAt (R.zeroDomain_open.mem_nhds hz)).mdifferentiableAt
    (by simp)
  rw [R.second_pullback hd (R.zeroLevel_source hz),R.zeroLevel_deriv hz,R.zeroLevel_deriv hz,
    R.K_pullback hz]
  rfl

end Curvature.Registration.Reference
