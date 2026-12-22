import Curvature.Initial.CapArea
import Curvature.Initial.AngularChain.Round
import Curvature.Angular.Arc

/-!
# Chordal caps and endpoint bounds on the round sphere

Lemma 58.1 (`st:fm078-1:round-caps`). The metric balls use chordal
distance, the length of the unit-speed arc is the round angle,
and the derivative bound uses the Euclidean tangent plane.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial
open Angular (Sphere Space planeAt identifyPlane tangentIncl roundAngle sphereVelocity)
open Coercivity (radial radial_smooth radial_unit)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace RoundCaps

theorem angle (ν w : Sphere) :
    roundAngle ν w = 2 * Real.arcsin (‖w.val - ν.val‖ / 2) := by
  obtain ⟨hl,hu⟩ := Angular.roundAngle_mem ν w
  rw [norm_sub_rev,Angular.chord_eq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
  ring

theorem dist_le (ν w : Sphere) :
    roundAngle ν w ≤ π/2 * dist w ν := by
  rw [Subtype.dist_eq,dist_eq_norm,norm_sub_rev]
  linarith only [(div_le_iff₀ Real.pi_pos).mp (Angular.chord_lower ν w)]

theorem area (ν : Sphere) {r : ℝ} (hr : 0 ≤ r) :
    Angular.σ (ball ν r) = ENNReal.ofReal (π * min r 2 ^ 2) ∧
    Angular.σ (closedBall ν r) = ENNReal.ofReal (π * min r 2 ^ 2) :=
  CapArea.caps ν hr

theorem arc (ν w : Sphere) :
    ∃ (e : planeAt ν) (c : ℝ → Sphere), ‖e‖ = 1 ∧
      (∀ t, (c t).val = Real.cos t • ν.val + Real.sin t • e.val) ∧
      c 0 = ν ∧ c (roundAngle ν w) = w ∧
      ContDiff ℝ ∞ (fun t => (c t).val) ∧
      (∀ t, ‖deriv (fun s => (c s).val) t‖ = 1) ∧
      Angular.roundLength c 0 (roundAngle ν w) = roundAngle ν w := by
  obtain ⟨v,hv,ho,he⟩ := Angular.exists_arc_direction ν w
  have ht : v ∈ planeAt ν := by
    rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact ho
  refine ⟨⟨v,ht⟩,Angular.greatCircle ν v hv ho,hv,fun _ => rfl,
    Subtype.ext (by simp [Angular.greatCircle]),Subtype.ext he,
    Angular.greatCircle_smooth ν v hv ho,Angular.greatCircle_speed ν v hv ho,?_⟩
  simp only [Angular.roundLength,Angular.greatCircle_speed,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The round differential, with its domain carrying the induced
norm. Evaluation is the angular differential of Lemma 49.4. -/
def differential (f : Sphere → E) (w : Sphere) : planeAt w →L[ℝ] E :=
  (fderiv ℝ (f ∘ radial) w.val).comp (planeAt w).subtypeL

theorem differential_apply (f : Sphere → E) (w : Sphere) (e : planeAt w) :
    differential f w e = AngularChain.d f w e := rfl

theorem differential_eq {f : Sphere → E} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) 1 f)
    (w : Sphere) (e : TangentSpace (𝓡 2) w) :
    differential f w (identifyPlane w e) = mfderiv (𝓡 2) 𝓘(ℝ,E) f w e := by
  have hd := ((hf (radial w.val)).comp w.val ((radial_smooth w).of_le (by simp))).contDiffAt
  have he := AngularChain.restrict (hd.differentiableAt one_ne_zero) e
  rw [show (f ∘ radial) ∘ (Subtype.val : Sphere → Space) = f by
    funext y; simp only [Function.comp_apply,radial_unit]] at he
  exact he

theorem velocity_unit {c : ℝ → Sphere} (hc : ContDiff ℝ ∞ (fun t => (c t).val))
    (hs : ∀ t, ‖deriv (fun r => (c r).val) t‖ = 1) (t : ℝ) :
    ‖identifyPlane (c t) (sphereVelocity c t)‖ = 1 := by
  have hd := Angular.sphere_curve_contMDiff (c := c) (hc.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω)))
  change ‖tangentIncl (c t) (sphereVelocity c t)‖ = 1
  rw [Angular.tangentIncl_velocity hd,hs]

theorem increment [FiniteDimensional ℝ E] {f : Sphere → E}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) 1 f) {K : ℝ} (hK : ∀ w, ‖differential f w‖ ≤ K)
    (ν w : Sphere) :
    ‖f w - f ν‖ ≤ K * roundAngle ν w := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨_,c,_,_,ha,hb,hc,hs,_⟩ := arc ν w
  have hd := Angular.sphere_curve_contMDiff (c := c) (hc.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω)))
  have he := Angular.integral_sphere_differential hd hf 0 (roundAngle ν w)
  rw [ha,hb] at he
  rw [← he]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) ?_).trans_eq ?_
  · intro t _
    rw [← differential_eq hf]
    exact ((differential f (c t)).le_of_opNorm_le (hK (c t)) _).trans_eq
      (by rw [velocity_unit hc hs,mul_one])
  · rw [sub_zero,abs_of_nonneg (Angular.roundAngle_mem ν w).1]

end RoundCaps
end Curvature.Initial
