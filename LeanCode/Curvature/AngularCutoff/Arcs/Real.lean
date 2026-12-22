import Curvature.Dispersive.Phase.Angular
import Curvature.Geometry.Optical.Smooth
import Curvature.Measure.Divergence.Chart
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Real tangent fields on the round sphere in Cartesian components

For `st:fm115-1:spherical-arcs`. A tangent field is identified with a map to
three-space that is orthogonal to the position. Its regularity can be read
from the Cartesian components, because the projected coordinate vectors are
the round gradients of the coordinate functions. The Levi-Civita derivative
is the projection of the derivative of any ambient extension, and the
divergence is the corresponding trace.
-/

open Filter Metric Set Manifold IsManifold Bundle Module
open scoped ContDiff Manifold RealInnerProductSpace Topology
noncomputable section

namespace Curvature.AngularCutoff.Arcs
open Angular (Sphere Space ChartPlane planeAt planeAt_eq identifyPlane tangentIncl)
open Dispersive (angularD angularD_apply angularGradient angularGradient_pair)
open Initial.CapArea (project)
open Initial.Coercivity (project_apply projected_pair)
open Initial.RoundConnection (cartesian cartesian_tangent)
open Coarea.Polar (roundMetric round_riemannian)

local notation "I" => (𝓡 2)
local notation "R" => round_riemannian.toSmoothMetric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {z : Sphere}

theorem tangent_inner (z : Sphere) (v : planeAt z) : ⟪z.val, v.val⟫ = 0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right, ← planeAt_eq]
  exact v.property

theorem project_tangent {v : Space} (hv : ⟪z.val, v⟫ = 0) : (project z v).val = v := by
  rw [project_apply, hv, zero_smul, sub_zero]

theorem project_plane (v : planeAt z) : project z v.val = v :=
  Subtype.ext (project_tangent (tangent_inner z v))

/-- Differentiating a germ on the sphere through an ambient extension. -/
theorem restrict_germ {f : Sphere → F} {U : Space → F} (hU : DifferentiableAt ℝ U z.val)
    (he : ∀ᶠ w : Sphere in 𝓝 z, U w.val = f w) (u : TangentSpace I z) :
    (show F from mfderiv I 𝓘(ℝ, F) f z u) = fderiv ℝ U z.val (tangentIncl z u) := by
  have h : U ∘ (Subtype.val : Sphere → Space) =ᶠ[𝓝 z] f := he
  have hd := h.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, F))
  exact (DFunLike.congr_fun hd u).symm.trans (Initial.AngularChain.restrict hU u).symm

/-- The differential on the sphere is the restriction of the derivative of any
ambient extension. -/
theorem angularD_ambient {f : Sphere → F} {U : Space → F} (hU : DifferentiableAt ℝ U z.val)
    (he : ∀ᶠ w : Sphere in 𝓝 z, U w.val = f w) (v : planeAt z) :
    angularD f z v = fderiv ℝ U z.val v.val := by
  obtain ⟨u, rfl⟩ := (identifyPlane z).surjective v
  rw [angularD_apply]
  exact restrict_germ hU he u

/-- The component of a real gradient in a coordinate direction. -/
theorem gradient_component {f : Sphere → ℝ} {U : Space → ℝ} (hU : DifferentiableAt ℝ U z.val)
    (he : ∀ᶠ w : Sphere in 𝓝 z, U w.val = f w) (e : Space) :
    ⟪(angularGradient f z).val, e⟫ = fderiv ℝ U z.val (project z e).val := by
  rw [← angularD_ambient hU he, ← angularGradient_pair, Submodule.coe_inner,
    real_inner_comm (project z e).val, projected_pair (tangent_inner z _)]
  exact real_inner_comm _ _

/-- The tangent field with prescribed Cartesian components, projected to the
tangent planes. -/
def field (A : Sphere → Space) : TangentField ChartPlane Sphere :=
  fun z => (identifyPlane z).symm (project z (A z))

theorem field_incl (A : Sphere → Space) (z : Sphere) :
    tangentIncl z (field A z) = (project z (A z)).val :=
  congrArg Subtype.val ((identifyPlane z).apply_symm_apply (project z (A z)))

theorem cartesian_field {A : Sphere → Space} (hA : ∀ w, ⟪w.val, A w⟫ = 0) :
    cartesian (field A) = A :=
  funext fun w => (field_incl A w).trans (project_tangent (hA w))

/-- The round gradient of a coordinate function. -/
def coordinate (i : Fin 3) : TangentField ChartPlane Sphere :=
  gradient I roundMetric fun w => w.val i

theorem coordinate_smooth (i : Fin 3) : ContMDiff I (I).tangent ∞ (T% (coordinate i)) := by
  have hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun w : Sphere => w.val i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp contMDiff_coe_sphere
  exact contMDiffOn_univ.mp (Optical.smooth_gradient R isOpen_univ hc.contMDiffOn)

theorem coordinate_incl (i : Fin 3) (z : Sphere) :
    tangentIncl z (coordinate i z) = (project z (EuclideanSpace.single i 1)).val := by
  have he : identifyPlane z (coordinate i z) = project z (EuclideanSpace.single i 1) := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨u, rfl⟩ := (identifyPlane z).surjective v
    have h := (R).gradient_pairing (fun w : Sphere => w.val i) z u
    have hd := Initial.AngularChain.restrict (w := z)
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt u
    rw [ContinuousLinearMap.fderiv] at hd
    rw [Submodule.coe_inner, Submodule.coe_inner, projected_pair (tangent_inner z _)]
    refine (h.trans hd.symm).trans ?_
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  exact congrArg Subtype.val he

theorem field_sum (A : Sphere → Space) : field A = ∑ i, (fun w => A w i) • coordinate i := by
  funext w
  apply Angular.tangentIncl_injective w
  have he : A w = ∑ i, A w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [field_incl, Finset.sum_apply, map_sum]
  simp only [Pi.smul_apply', map_smul, coordinate_incl]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]

/-- Regularity in Cartesian components gives regularity of the tangent field. -/
theorem field_smooth {n : ℕ∞ω} (hn : n ≤ ∞) {A : Sphere → Space}
    (hA : ContMDiff I 𝓘(ℝ, Space) n A) : ContMDiff I (I).tangent n (T% (field A)) := by
  rw [field_sum]
  have h (i : Fin 3) : ContMDiff I (I).tangent n (T% ((fun w => A w i) • coordinate i)) :=
    ContMDiff.smul_section ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp hA)
      ((coordinate_smooth i).of_le hn)
  have hs := ContMDiff.sum_section (s := Finset.univ) fun i _ => h i
  convert! hs using 2 with w

/-- The round connection is the projection of the ambient derivative of any extension. -/
theorem connection_ambient {Y : TangentField ChartPlane Sphere} {V : Space → Space}
    (hY : MDifferentiableAt I (I).tangent (T% Y) z) (hV : DifferentiableAt ℝ V z.val)
    (he : ∀ᶠ w : Sphere in 𝓝 z, V w.val = cartesian Y w) (u : TangentSpace I z) :
    identifyPlane z ((R).vectorDerivative Y z u) =
      project z (fderiv ℝ V z.val (tangentIncl z u)) := by
  rw [Initial.RoundConnection.projected hY]
  exact congrArg (project z) (restrict_germ hV he u)

/-- The divergence is the trace of the projected ambient derivative. -/
theorem divergence_ambient {Y : TangentField ChartPlane Sphere} {V : Space → Space}
    (hY : MDifferentiableAt I (I).tangent (T% Y) z) (hV : DifferentiableAt ℝ V z.val)
    (he : ∀ᶠ w : Sphere in 𝓝 z, V w.val = cartesian Y w) :
    (R).divergence Y z =
      ∑ i, (project z (fderiv ℝ V z.val (EuclideanSpace.single i 1))).val i := by
  let D : Space →ₗ[ℝ] planeAt z :=
    (project z).toLinearMap ∘ₗ (fderiv ℝ V z.val).toLinearMap
  have h : (identifyPlane z).conj ((R).vectorDerivative Y z).toLinearMap =
      D ∘ₗ (planeAt z).subtype := by
    apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := (identifyPlane z).surjective v
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change identifyPlane z ((R).vectorDerivative Y z
      ((identifyPlane z).symm (identifyPlane z u))) = _
    rw [LinearEquiv.symm_apply_apply, connection_ambient hY hV he]
    rfl
  rw [SmoothMetric.divergence, ← LinearMap.trace_conj' _ (identifyPlane z), h,
    LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

end Curvature.AngularCutoff.Arcs
