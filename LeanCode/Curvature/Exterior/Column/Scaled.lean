import Curvature.Exterior.Column.Physical.Basic
import Curvature.Exterior.Comparison
import Curvature.Exterior.ScaledEstimates

/-!
# Physical data on a short column

In Step 2 of `st:fd094-1:comparison` first rescale at the exterior centre,
then at the column centre. The two positive dilations preserve the lapse
and spatial metric comparisons. The acceleration formula is valid for
any smooth normal extension, including on both time faces.
-/

open Set
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column.Scaled

open Einstein (X SpatialVector point spacePart)
open Einstein.BottomConstraints (Data NormalExtension ambient domain mem_domain)
open Parabolic.Graph (metricGradient)
open Weighted.TensorChange (Comparable)

def fields (f : Fields) (j : ℕ) (c : SpatialVector) (ρ : ℝ) (p : SpatialVector) :=
  (f.scaled (radius j) c).scaled (16*ρ) p

theorem scale (ρ : ℝ) : lengthScale (16*ρ) = ρ := by unfold lengthScale; ring

theorem duration (f : Fields) (j : ℕ) (c : SpatialVector) (ρ : ℝ) (p : SpatialVector) :
    (fields f j c ρ p).S = width f j / ρ := by
  change width f j / lengthScale (16*ρ) = _
  rw [scale]

theorem placement_event (ρ : ℝ) (p : SpatialVector) (t : ℝ) (x : SpatialVector) :
    placement (16*ρ) p (point t x) = point (ρ*t) (p + ρ • x) := by
  rw [placement_point,scale]

theorem spatial_zero (f : Fields) (j : ℕ) (c : SpatialVector) (ρ : ℝ) (p x : SpatialVector) :
    (fields f j c ρ p).spatial 0 x = (f.scaled (radius j) c).spatial 0 (p + ρ • x) := by
  change ((f.scaled (radius j) c).g (placement (16*ρ) p (point 0 x))).val = _
  rw [placement_event,mul_zero]
  rfl

variable {P : Parameters} {η : ℝ} {f : Fields} (d : Input P η f)
    (j : ℕ) (c : SpatialVector) {ρ : ℝ} (hρ : 0 < ρ) (p : SpatialVector)

local notation "Δ" => fields f j c ρ p

include hρ

theorem maps (f : Fields) :
    MapsTo (placement (16*ρ) p) (domain (fields f j c ρ p).S univ)
      (f.scaled (radius j) c).D :=
  Rescale.maps_domain _ (by positivity : 0 < 16*ρ) p

theorem metric_pullback (f : Fields) (z u v : X) :
    (fields f j c ρ p).spacetime z u v =
      (ρ^2)⁻¹ * (f.scaled (radius j) c).spacetime (placement (16*ρ) p z)
        (fderiv ℝ (placement (16*ρ) p) z u) (fderiv ℝ (placement (16*ρ) p) z v) := by
  have he := Rescale.metric_pullback (f.scaled (radius j) c).n (f.scaled (radius j) c).g
    (by positivity : 0 < 16*ρ) p z u v
  rw [scale] at he
  exact he

omit hρ in
theorem normal_pushforward (f : Fields) (z : X) :
    fderiv ℝ (placement (16*ρ) p) z ((fields f j c ρ p).T z) =
      ρ • (f.scaled (radius j) c).T (placement (16*ρ) p z) := by
  rw [Rescale.placement_deriv_apply,scale]
  rfl

include d

theorem data : Data (Δ).S univ (Δ).n (Δ).g :=
  Rescale.data (by positivity : 0 < 16*ρ) p (d.scaled_data (radius_pos j) c)

theorem second_zero (x : SpatialVector) :
    (Δ).k 0 x = ρ • (f.scaled (radius j) c).k 0 (p + ρ • x) := by
  have he := Rescale.initial (by positivity : 0 < 16*ρ) p (d.scaled_data (radius_pos j) c) x
  conv_rhs at he => rw [scale]
  exact he

theorem lapse_bounds : ∀ z ∈ domain (Δ).S univ, (Δ).n z ∈ Icc (1/2:ℝ) 1 :=
  fun _ hz => d.lapse _ (Rescale.maps_domain _ (radius_pos j) c (maps j c hρ p f hz))

theorem lapse : ∀ z ∈ domain (Δ).S univ, (Δ).n z ≤ 1 :=
  fun z hz => (lapse_bounds d j c hρ p z hz).2

theorem bounds : ∀ z ∈ domain (Δ).S univ, Comparable ((Δ).g z).val P.Λ⁻¹ P.Λ :=
  fun _ hz => d.bounds _ (Rescale.maps_domain _ (radius_pos j) c (maps j c hρ p f hz))

theorem lower : ∀ z ∈ domain (Δ).S univ, ∀ v : SpatialVector,
    P.Λ⁻¹ * ‖v‖^2 ≤ RicciCoordinates.form ((Δ).g z).val v v := by
  intro z hz v
  rw [Parabolic.Graph.form_dot]
  exact (bounds d j c hρ p z hz v).1

private theorem accel_point (A : NormalExtension (Δ).S univ (Δ).n (Δ).g)
    {t : ℝ} {x : SpatialVector} (ht : t ∈ Icc 0 (Δ).S) (hv : point t x ∈ A.V) :
    accel A (point t x) =
      ρ • f.scaledAcceleration (radius j) c (placement (16*ρ) p (point t x)) := by
  have ht' : lengthScale (16*ρ) * t ∈ Icc 0 (f.scaled (radius j) c).S := by
    have hm := maps j c hρ p f (mem_domain.mpr ⟨ht,mem_univ x⟩)
    rw [Fields.D,placement_point,mem_domain] at hm
    exact hm.1
  have he : accel A (point t x) = point 0
      (metricGradient ((Δ).spatial t) (Real.log ∘ (Δ).lapse t) x) :=
    Rescale.acceleration (data d j c hρ p) A ht hv
  rw [he,fields,Fields.scaled_gradient,d.scaled_logVector (radius_pos j) c ht',
    Fields.scaledAcceleration,placement_point (16*ρ),scale]
  exact map_smul Einstein.CanonicalData.sliceIn ρ _

/-- The extra factor in the acceleration length is exactly the radius
of the second dilation. -/
theorem accel_length (A : NormalExtension (Δ).S univ (Δ).n (Δ).g)
    (z : X) (hz : z ∈ domain (Δ).S univ) (hv : z ∈ A.V) :
    Real.sqrt (ambient (Δ).n (Δ).g z (accel A z) (accel A z)) =
      ρ * f.scaledLength (radius j) c (placement (16*ρ) p z) := by
  have he := accel_point d j c hρ p A (t := z 0) (x := spacePart z) hz.1
    (by rwa [Einstein.point_spacePart])
  rw [Einstein.point_spacePart] at he
  rw [he,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hρ.le]
  rfl

theorem acceleration (hsmall : ρ * lengthScale (radius j) * P.K * η ≤ 1)
    (A : NormalExtension (Δ).S univ (Δ).n (Δ).g) (z : X) (hz : z ∈ domain (Δ).S univ) (hv : z ∈ A.V) :
    Real.sqrt (ambient (Δ).n (Δ).g z (accel A z) (accel A z)) ≤ 1 := by
  rw [accel_length d j c hρ p A z hz hv]
  refine (mul_le_mul_of_nonneg_left
    (d.scaled_length_le (radius_pos j) c (maps j c hρ p f hz)) hρ.le).trans ?_
  simpa only [mul_assoc] using hsmall

theorem acceleration_global (hsmall : ρ * lengthScale (radius j) * P.K * η ≤ 1)
    (A : NormalExtension (Δ).S univ (Δ).n (Δ).g) (ha : A.V = univ) :
    ∀ z ∈ domain (Δ).S univ, Real.sqrt (ambient (Δ).n (Δ).g z (accel A z) (accel A z)) ≤ 1 :=
  fun z hz => acceleration d j c hρ p hsmall A z hz (ha.ge (mem_univ z))

end Curvature.Exterior.Column.Scaled
