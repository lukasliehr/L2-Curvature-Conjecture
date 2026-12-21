import Curvature.Geometry.Optical.Smooth
import Curvature.Geometry.LeviCivita
import Curvature.Measure.Coarea.FoliationChart
import Curvature.Measure.Coarea.Boundary

/-!
# Regular local level data and their normal

Definition 46.7 (`st:fm059-1:local-levels`). The ambient manifold
has a boundaryless model. The real function needs to be smooth and
regular only on the indicated open set. All assertions about the
normal and the lapse are restricted to that set.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

structure Data (g : BilinearField I M) (U : Set M) (u : M → ℝ) : Prop where
  dim : finrank ℝ V = 3
  metric : IsRiemannian I g
  open_set : IsOpen U
  smooth : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ u U
  regular : ∀ p ∈ U, mvfderiv I u p ≠ 0

def lapse (g : BilinearField I M) (u : M → ℝ) (p : M) :=
  (√(g p (gradient I g u p) (gradient I g u p)))⁻¹

def normal (g : BilinearField I M) (u : M → ℝ) : TangentField V M :=
  fun p => lapse g u p • gradient I g u p

def proj (g : BilinearField I M) (u : M → ℝ) (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p :=
  ContinuousLinearMap.id ℝ _ - (g p (normal g u p)).smulRight (normal g u p)

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ M] in
theorem proj_apply (g : BilinearField I M) (u : M → ℝ) (p : M) (v : TangentSpace I p) :
    proj g u p v = v - g p (normal g u p) v • normal g u p := rfl

namespace Data
variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

include D

theorem gradient_ne (hp : p ∈ U) : gradient I g u p ≠ 0 := by
  intro h
  apply D.regular p hp
  ext v
  rw [← D.metric.gradient_pairing,h,map_zero]

theorem positive (hp : p ∈ U) :
    0 < g p (gradient I g u p) (gradient I g u p) :=
  D.metric.positive p _ (D.gradient_ne hp)

theorem lapse_pos (hp : p ∈ U) : 0 < lapse g u p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (D.positive hp))

theorem unit (hp : p ∈ U) : g p (normal g u p) (normal g u p) = 1 := by
  rw [normal,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    lapse,inv_pow,Real.sq_sqrt (D.positive hp).le,inv_mul_cancel₀ (D.positive hp).ne']

theorem pairing (v : TangentSpace I p) :
    g p (normal g u p) v = lapse g u p * mvfderiv I u p v := by
  rw [normal,map_smul,smul_apply,smul_eq_mul,D.metric.gradient_pairing]

theorem differential (hp : p ∈ U) (v : TangentSpace I p) :
    mvfderiv I u p v = (lapse g u p)⁻¹ * g p (normal g u p) v := by
  rw [D.pairing,inv_mul_cancel_left₀ (D.lapse_pos hp).ne']

theorem normal_iff (hp : p ∈ U) (v : TangentSpace I p) :
    g p (normal g u p) v = 0 ↔ mvfderiv I u p v = 0 := by
  rw [D.pairing,mul_eq_zero,or_iff_right (D.lapse_pos hp).ne']

theorem surjective (hp : p ∈ U) : Function.Surjective (mvfderiv I u p) := by
  intro r
  refine ⟨(r * lapse g u p) • normal g u p,?_⟩
  rw [map_smul,smul_eq_mul,D.differential hp,D.unit hp,mul_one,mul_assoc,
    mul_inv_cancel₀ (D.lapse_pos hp).ne',mul_one]

theorem proj_tangent (hp : p ∈ U) (v : TangentSpace I p) :
    mvfderiv I u p (proj g u p v) = 0 := by
  apply (D.normal_iff hp _).mp
  rw [proj_apply,map_sub,map_smul,smul_eq_mul,D.unit hp,mul_one,sub_self]

theorem proj_of_tangent {v : TangentSpace I p} (hv : mvfderiv I u p v = 0) :
    proj g u p v = v := by
  rw [proj_apply,D.pairing,hv,mul_zero,zero_smul,sub_zero]

theorem proj_idem (hp : p ∈ U) (v : TangentSpace I p) :
    proj g u p (proj g u p v) = proj g u p v :=
  D.proj_of_tangent (D.proj_tangent hp v)

theorem proj_normal (hp : p ∈ U) : proj g u p (normal g u p) = 0 := by
  rw [proj_apply,D.unit hp,one_smul,sub_self]

theorem proj_orthogonal (hp : p ∈ U) (v w : TangentSpace I p) :
    g p (v - proj g u p v) (proj g u p w) = 0 := by
  rw [proj_apply g u p v,sub_sub_cancel,map_smul,smul_apply,
    (D.normal_iff hp _).mpr (D.proj_tangent hp w),smul_zero]

theorem ambient_connection : IsLeviCivitaOn D.metric.toSmoothMetric.cov g U :=
  D.metric.toSmoothMetric.isLeviCivitaOn D.open_set

end Data
end Curvature.Initial.LocalLevels
