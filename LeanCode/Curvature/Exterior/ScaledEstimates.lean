import Curvature.Einstein.IntegralOrder
import Curvature.Exterior.ScaledFields

/-!
# Pointwise and integrated rescaled acceleration

Lemma 70.5 (`st:fd094-1:rescale`). The length in the positive
normal complement gains exactly the length scale. Its time integral
on a vertical line is controlled on the full closed interval since
the rescaled width times the length scale is the physical width.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior

open Einstein (X SpatialVector point)
open Einstein.BottomConstraints (domain mem_domain NormalExtension ambient)
open Sobolev (axis)

variable {p : Parameters} {η t R : ℝ} {f : Fields} {x : SpatialVector}

namespace Fields

def scaledAcceleration (f : Fields) (R : ℝ) (c : SpatialVector) (z : X) :=
  point 0 (lengthScale R • f.logVector (placement R c z))

def scaledLength (f : Fields) (R : ℝ) (c : SpatialVector) (z : X) :=
  let a := f.scaledAcceleration R c z
  Real.sqrt ((f.scaled R c).spacetime z a a)

theorem scaled_orthogonal (f : Fields) (R : ℝ) (c : SpatialVector) (z : X) :
    (f.scaled R c).spacetime z ((f.scaled R c).T z) (f.scaledAcceleration R c z) = 0 :=
  Einstein.BottomConstraints.normal_orthogonal _ _ _ _

theorem scaledLength_eq (f : Fields) (hR : 0 < R) (c : SpatialVector) (z : X) :
    f.scaledLength R c z = lengthScale R * f.accelerationSize (placement R c z) := by
  simp only [scaledLength,scaledAcceleration,spacetime,Einstein.BottomConstraints.ambient_spatial,
    map_smul,smul_apply,smul_eq_mul,scaled,Function.comp_apply,accelerationSize]
  rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (scale_pos hR).le]

end Fields

namespace Input

variable (d : Input p η f)
include d

theorem accelerationSize_le {z : X} (hz : z ∈ f.D) : f.accelerationSize z ≤ p.K * η := by
  have hh := (d.accelerationSize_eq hz.1 (Einstein.spacePart z)).trans_le
    (d.log_le hz.1 (Einstein.spacePart z))
  rwa [Einstein.point_spacePart] at hh

theorem scaled_length_le (hR : 0 < R) (c : SpatialVector)
    {z : X} (hz : z ∈ (f.scaled R c).D) :
    f.scaledLength R c z ≤ lengthScale R * (p.K * η) := by
  rw [Fields.scaledLength_eq _ hR]
  exact mul_le_mul_of_nonneg_left (d.accelerationSize_le
    (Rescale.maps_domain _ hR c hz)) (scale_pos hR).le

theorem scaled_length_continuous (hR : 0 < R) (c : SpatialVector) :
    ContinuousOn (f.scaledLength R c) (f.scaled R c).D := by
  rw [show f.scaledLength R c =
    (fun z => lengthScale R * f.accelerationSize (placement R c z))
    from funext (f.scaledLength_eq hR c)]
  exact continuousOn_const.mul (d.accelerationSize_continuous.comp
    (Rescale.placement_smooth R c).continuous.continuousOn (Rescale.maps_domain _ hR c))

theorem scaled_integral (hR : 0 < R) (c y : SpatialVector) :
    let f' := f.scaled R c
    let u := fun r => f'.n (point r y) * f.scaledLength R c (point r y)
    ContinuousOn u (Icc 0 f'.S) ∧ (∫ r in Icc (0:ℝ) f'.S, u r) ≤ p.K * η := by
  intro f' u
  have hc : Continuous (fun r => point r y) := Einstein.spacetime.continuous.comp
    (continuous_id.prodMk continuous_const)
  have hm : MapsTo (fun r => point r y) (Icc 0 f'.S) f'.D :=
    fun r hr => point_mem (f := f') hr y
  have hu : ContinuousOn u (Icc 0 f'.S) :=
    ((d.scaled_data hR c).lapse_smooth.continuousOn.comp hc.continuousOn hm).mul
      ((d.scaled_length_continuous hR c).comp hc.continuousOn hm)
  refine ⟨hu,(Einstein.integral_order (g := fun _ => lengthScale R * (p.K * η)) hu
    continuousOn_const ?_).trans ?_⟩
  · intro r hr
    have hn : f'.n (point r y) ≤ 1 :=
      (d.lapse _ (Rescale.maps_domain _ hR c (hm hr))).2
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hn).trans (d.scaled_length_le hR c (hm hr))
  · rw [Einstein.integral_constant (d.scaled_data hR c).duration.le,← mul_assoc]
    change f.S / lengthScale R * lengthScale R * _ ≤ _
    rw [div_mul_cancel₀ _ (scale_pos hR).ne']
    exact mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans p.size) d.small.1) d.time

/-- The extension is quantified after the pointwise bound, so it
may be chosen independently at each point, including either cap. -/
theorem acceleration_bounds (hR : 0 < R) (c y : SpatialVector) :
    let f' := f.scaled R c
    (∀ t ∈ Icc 0 f'.S, f.scaledLength R c (point t y) ≤ lengthScale R * (p.K * η) ∧
      ∀ A : NormalExtension f'.S univ f'.n f'.g, point t y ∈ A.V →
        let T := Einstein.BottomConstraints.normal A.N
        let z := point t y
        fderiv ℝ T z (T z) + Chart.christoffel (ambient A.N A.G) z (T z) (T z) =
          f.scaledAcceleration R c z) ∧
    (∫ r in Icc (0:ℝ) f'.S, f'.n (point r y) * f.scaledLength R c (point r y)) ≤ p.K * η :=
  ⟨fun _ ht => ⟨d.scaled_length_le hR c (point_mem ht y),
    fun A hv => d.scaled_acceleration hR c ht A hv⟩,(d.scaled_integral hR c y).2⟩

end Input
end Curvature.Exterior
