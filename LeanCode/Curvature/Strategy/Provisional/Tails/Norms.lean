import Curvature.Strategy.Provisional.Ordinary.OrdinaryBounds
import Curvature.Strategy.Provisional.SurfaceArea
import Curvature.Strategy.Provisional.Tails.Comparison
import Curvature.Strategy.Provisional.Tails.Domination

/-!
# Plane norms in the transported charts

For `st:a28-optical-prefix:tails`. The profile at the radius of the label bounds a screen length for
all times. So its time maximum on every ray is square integrable over the label plane, uniformly in
the level. The area lemma bounds the density of the induced area by `ΛD²`, which gives the norms on
the slices of the faces.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.Tails

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (join join_norm)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D K : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {t : ℝ} {N : ℕ} {u : ℕ → ℝ}

theorem join_plane (v : R₂) : ‖join ((0:ℝ),v)‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [join_norm]
  simp

namespace Controlled
variable {C : FaceChart T σ θ} (H : Controlled C D)
include H

/-- The density of the induced area lies between `(ΛD²)⁻¹` and `ΛD²`. -/
theorem density (h : UniformDatum T Λ) (hD : 1 ≤ D) (ht : t ∈ Icc 0 S) (q : FaceLabels) :
    (Λ*D^2)⁻¹ ≤ C.density (t,q) ∧ C.density (t,q) ≤ Λ*D^2 := by
  let I := ContinuousLinearMap.inr ℝ ℝ R₂
  let F : R₂ →L[ℝ] R₂ →L[ℝ] ℝ := (C.metric (t,q)).bilinearComp I I
  refine plane_density_bounds (EuclideanSpace.basisFun (Fin 2) ℝ) (F := F) (C := Λ*D^2)
    (fun v w => C.metric_symm ht q _ _)
    (one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ hD)) fun v => ?_
  have k := C.comparison_of_differentials h hD H.forward H.backward t ht q (0,v)
  rwa [← join_norm,join_plane] at k

end Controlled

section Plane
variable (C : FaceChart T σ θ) (hK : 0 ≤ K) (hp : ∀ r, 0 ≤ profile N u r)
    (hu : Summable fun j : ℕ => 2^(3*j) * u j^2) {k : ℕ} {F : SlotField k}
    (hF : ∀ t ∈ Icc 0 S, ∀ q : FaceLabels,
      (T.phase σ).size (t,C.X (t,q)) θ (F (t,C.X (t,q))) ≤ K * profile N u ‖join q‖)
include hK hp hu hF

/-- The norm in `L²(dy)` of the time maximum over the rays, uniformly in the level. -/
theorem maxNorm_le (c : ℝ) :
    C.maxNorm c S (fieldLength T σ θ F) ≤ ENNReal.ofReal (K * √(massBound N u)) := by
  refine eLpNorm_le_profile (ρ := fun y : R₂ => ‖join (c,y)‖) hK massBound_nonneg hp
    (.of_forall fun y => ?_) (lintegral_plane hu c)
  rw [enorm_eq_self]
  refine iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal ?_
  exact (abs_of_nonneg (Optical.AngularGeometry.PositivePhase.size_nonneg _ _)).trans_le
    (hF t ht (c,y))

/-- The norm in `L²(P_t,dA_t)` of the screen length, uniformly in the time and in the level. -/
theorem slice_norm_le (H : Controlled C D) (h : UniformDatum T Λ) (hD : 1 ≤ D) (c : ℝ)
    (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => fieldLength T σ θ F (t,x)) 2 (faceArea T σ θ c t) ≤
      ENNReal.ofReal (K * √(Λ*D^2 * massBound N u)) := by
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le h.one
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hm : Measurable fun x : Space => ‖join (C.inverse (t,x))‖ :=
    (join.continuous.comp (C.slices.smooth.spatial ht).continuous).norm.measurable
  refine eLpNorm_le_profile (ρ := fun x : Space => ‖join (C.inverse (t,x))‖) hK
    (mul_nonneg (by positivity) massBound_nonneg) hp (.of_forall fun x => ?_) ?_
  · have k := hF t ht (C.inverse (t,x))
    rw [C.slices.left t ht x] at k
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_of_nonneg ?_).trans_le k)
    exact Optical.AngularGeometry.PositivePhase.size_nonneg _ _
  · refine (C.lintegral_section ht c (f := fun x => ENNReal.ofReal
      (profile N u ‖join (C.inverse (t,x))‖^2))
      ((profile_measurable.comp hm).pow_const 2).ennreal_ofReal).trans_le ?_
    refine (lintegral_mono fun y => mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (H.density h hD ht (c,y)).2) _).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (p := Λ*D^2) (by positivity)]
    refine mul_le_mul_right (le_trans (le_of_eq (lintegral_congr fun y => ?_))
      (lintegral_plane hu c)) _
    rw [C.slices.right t ht]

end Plane

end Curvature.Strategy.Provisional.Tails
