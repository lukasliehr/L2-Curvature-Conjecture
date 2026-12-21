import Curvature.Harmonic.RadiusProperties
import Curvature.Harmonic.RicciScaling

/-!
# Reduction to unit radius and unit Ricci bound

Lemma 17.13 (`st:harmonic-a:normalization`). First extend the normalized
hypothesis to disconnected carriers by applying it on the component of
the centre in the same universe. Then rescale the metric at the radius
determined by the actual Ricci norm on the original ball.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Harmonic

open LimitNotation

local notation "I" => 𝓘(ℝ, X)
universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {p : M} {R v ε c : ℝ}

/-- The restriction to the connected component changes neither the
pointed ball nor its radii, curvature norm and volume comparisons. -/
theorem normalized_on_component (hn : Normalized.{u} v ε c)
    (hk : IsCompact (closedBall hg p 2)) (hP : ricciSize hg (hg.spatialBall p 2) ≤ 1)
    (hv : Noncollapse hg p 1 v) : ENNReal.ofReal c ≤ radius hg ε p := by
  let N := componentDomain X p
  let o : N := ⟨p,mem_connectedComponent⟩
  letI : ConnectedSpace N := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hk' : IsCompact (closedBall (restrict_riemannian hg N) o 2) := by
    apply Subtype.isCompact_iff.mpr
    rw [component_closedBall hg p o]
    exact hk
  have hP' : ricciSize (restrict_riemannian hg N)
      ((restrict_riemannian hg N).spatialBall o 2) ≤ 1 := by
    rw [ricciSize_image,component_ball hg p o]
    exact hP
  have hv' : Noncollapse (restrict_riemannian hg N) o 1 v := by
    refine ⟨zero_lt_one,hv.2.1,fun q s hs hsub => ?_⟩
    have h := Set.image_mono (f := (Subtype.val : N → M)) hsub
    rw [component_ball hg p q,component_ball hg p o] at h
    rw [volume_image,component_ball hg p q]
    exact hv.2.2 q.val s hs h
  have h := hn.2.2.2 N _ (restrict_riemannian hg N) o hk' hP' hv'
  rw [component_radius hg p o] at h
  exact h

private theorem scale_bounds (hR : 0 < R) (P : ℝ) :
    let r := R / (1 + R * P^2)
    0 < r ∧ r ≤ R ∧ √r * P < 1 := by
  intro r
  have hd : 0 < 1 + R * P^2 := by positivity
  have hr : 0 < r := div_pos hR hd
  refine ⟨hr,div_le_self hR.le (le_add_of_nonneg_right (by positivity)),?_⟩
  apply lt_of_pow_lt_pow_left₀ (n := 2) zero_le_one
  rw [mul_pow,Real.sq_sqrt hr.le,one_pow]
  unfold r
  rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
  linarith

theorem normalization (hn : Normalized.{u} v ε c)
    (hk : IsCompact (closedBall hg p (2*R))) (hv : Noncollapse hg p R v) :
    let P := ricciSize hg (hg.spatialBall p (2*R))
    P < ⊤ ∧ ENNReal.ofReal (c * (R / (1 + R * P.toReal^2))) ≤ radius hg ε p := by
  intro P
  have hR := hv.1
  have hP : P < ⊤ := by
    apply ricciSize_finite hg
    apply hk.of_isClosed_subset isClosed_closure
    exact closure_minimal (fun _ hx => ⟨by positivity,le_of_lt hx⟩) (closedBall_closed hg p _)
  let r := R / (1 + R * P.toReal^2)
  obtain ⟨hr,hrR,hsmall⟩ := scale_bounds hR P.toReal
  let hh := rescaled_metric hg hr
  have he : r * 2 ≤ 2 * R := by unfold r; linarith
  have hsub : hh.spatialBall p 2 ⊆ hg.spatialBall p (2*R) := by
    rw [SpatialScaling.spatialBall_scale hg hr hh]
    exact fun _ hx => lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal he)
  have hk' : IsCompact (closedBall hh p 2) := by
    rw [closedBall_scale hg hr]
    exact hk.of_isClosed_subset (closedBall_closed hg p _) fun _ hx =>
      ⟨by positivity,hx.2.trans (ENNReal.ofReal_le_ofReal he)⟩
  have hP' : ricciSize hh (hh.spatialBall p 2) ≤ 1 := by
    rw [ricciSize_scale hg hr]
    refine (mul_le_mul_right (ricciSize_mono hg hsub) _).trans ?_
    have h := ENNReal.ofReal_le_ofReal hsmall.le
    rwa [ENNReal.ofReal_mul (Real.sqrt_nonneg _),ENNReal.ofReal_toReal hP.ne,
      ENNReal.ofReal_one] at h
  have hv' : Noncollapse hh p 1 v := by
    refine ⟨zero_lt_one,hv.2.1,fun q s hs hi => ?_⟩
    rw [mul_one] at hs hi
    have h := hi.trans hsub
    rw [SpatialScaling.spatialBall_scale hg hr hh] at h
    exact lower_volume_scale hg hr q (hv.2.2 q _ ⟨mul_pos hr hs.1,
      (mul_le_mul_of_nonneg_left hs.2 hr.le).trans he⟩ h)
  have h := normalized_on_component hh hn hk' hP' hv'
  rw [radius_scale hg hr] at h
  have ha := mul_le_mul_right h (ENNReal.ofReal r)
  rw [← mul_assoc,← ENNReal.ofReal_mul hr.le,← ENNReal.ofReal_mul hr.le,
    mul_inv_cancel₀ hr.ne',ENNReal.ofReal_one,one_mul,mul_comm r c] at ha
  exact ⟨hP,ha⟩

end Curvature.Harmonic
