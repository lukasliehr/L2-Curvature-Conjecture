import Curvature.Initial.SelectedGradientBounds.Algebra
import Curvature.Initial.SelectedGradient
import Curvature.Initial.ForcedStrip.Second

/-!
# Spatial bounds for the three angular jets

In the angular bounds of `st:initial-bounds:selected-phase:angular`,
the zeroth and first spatial differentials are uniformly small.
The last differential has exactly one additional term, the second
lapse variation, to be estimated after vertical integration.
-/

open Filter Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedGradientBounds
open Angular (Sphere)
open ForcedStrip
open Parabolic.Graph (Field Ambient)
open CutoffData (R)
open SelectedAngular (jet)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

def scale (CL : ℝ) := max CL (max (First.constant CL) (Second.constant CL))

def constant (CL Cp : ℝ) :=
  cost (scale CL) + 3 * Cp * (cost (scale CL) + 1)

variable {τ : Types} {CL Cp ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient}

theorem scale_one (h : 1 ≤ CL) : 1 ≤ scale CL := h.trans (le_max_left ..)

theorem constant_one (h : 1 ≤ CL) (hC : 1 ≤ Cp) : 1 ≤ constant CL Cp := by
  have hc := cost_one (scale_one h)
  exact hc.trans (le_add_of_nonneg_right (by positivity))

private theorem point {f : Ambient → ℝ} {r : ℝ}
    (hf : Norms.stripSup F w f ≤ ENNReal.ofReal r) (hr : 0 ≤ r) (hx : x ∈ F.S w) :
    |f x| ≤ r := by
  have ht := (show ‖f x‖ₑ ≤ Norms.stripSup F w f from le_iSup₂_of_le x hx le_rfl).trans hf
  rwa [← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_le_ofReal_iff hr] at ht

variable (h : Datum τ CL ε g k F) (hs : ε ≤ Second.threshold CL)

local notation "N" => F.N g w x

include h in
theorem normal_error (hx : x ∈ F.S w) : ‖N - w.val‖ ≤ CL * ε := by
  have hn : Norms.stripSup F w (fun z => ‖F.N g w z - w.val‖) ≤ ENNReal.ofReal (CL * ε) :=
    le_self_add.trans <| le_self_add.trans <| le_self_add.trans (h.low.normal w)
  simpa only [abs_norm] using point hn
    (mul_nonneg (zero_le_one.trans h.ambient.constant) h.ambient.positive.le) hx

include h hs

theorem angular_errors (d : Direction w) (hx : x ∈ F.S w) :
    |F.v w g d x| ≤ scale CL * ε ∧
    ‖F.W w g d x - d.e‖ ≤ scale CL * ε ∧
    ‖F.Z w g d x - -w.val‖ ≤ scale CL * ε := by
  have h₁ := First.estimate h (Second.first hs) d
  have h₂ := Second.estimate h hs d
  have hZ : SecondNormal.error F w g d ≤ ENNReal.ofReal (Second.constant CL) *
      ENNReal.ofReal ε := le_self_add.trans (le_self_add.trans h₂.2.2)
  have he := h.ambient.positive.le
  have hc := zero_le_one.trans (scale_one h.ambient.constant)
  have hr := mul_nonneg hc he
  have hf : ENNReal.ofReal (First.constant CL) * ENNReal.ofReal ε ≤
      ENNReal.ofReal (scale CL * ε) := by
    rw [ENNReal.ofReal_mul hc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      ((le_max_left ..).trans (le_max_right ..))) _
  have hg : ENNReal.ofReal (Second.constant CL) * ENNReal.ofReal ε ≤
      ENNReal.ofReal (scale CL * ε) := by
    rw [ENNReal.ofReal_mul hc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      ((le_max_right ..).trans (le_max_right ..))) _
  refine ⟨point (h₁.v_sup.trans hf) hr hx,?_,?_⟩
  · simpa only [abs_norm] using point (h₁.remainder_sup.trans hf) hr hx
  · unfold SecondNormal.error at hZ
    simpa only [abs_norm,sub_neg_eq_add] using point (hZ.trans hg) hr hx

theorem gradient (hmet : ∀ y, ‖g y - 1‖ ≤ 3 * Cp * ε) (hC : 1 ≤ Cp)
    (d : Direction w) (hx : x ∈ F.inside w) :
    ‖Optical.Dx (R F) w x‖ ≤ constant CL Cp * ε ∧
    ‖fderiv ℝ (jet (R F) w d 1) x‖ ≤ constant CL Cp * ε ∧
    ‖fderiv ℝ (jet (R F) w d 2) x‖ ≤ constant CL Cp * (ε + |F.secondLapse w g d x|) := by
  have hc := h.ambient.constant
  have he := h.ambient.positive.le
  have hL : CL * ε ≤ scale CL * ε := mul_le_mul_of_nonneg_right (le_max_left ..) he
  have hw : ‖w.val‖ = 1 := norm_eq_of_mem_sphere w
  have hl := Volume.half h w (First.small hc (Second.first hs)) x hx.1
  obtain ⟨hi,ha⟩ := inverse ((Volume.lapse_bound h w x hx.1).trans hL) hl
  obtain ⟨hv,hW,hZ⟩ := angular_errors h hs d hx.1
  obtain ⟨h₀,h₁,h₂⟩ := quotient (scale_one hc) he h.ambient.unit hi ha hv hw d.unit
    ((normal_error h hx.1).trans hL) hW hZ (F.secondLapse w g d x)
  rw [SelectedGradient.zero h hx,SelectedGradient.first h d hx,SelectedGradient.second h d hx]
  have hk := zero_le_one.trans (cost_one (scale_one hc))
  exact ⟨metric_error hk (zero_le_one.trans hC) he h.ambient.unit (hmet x) le_rfl hw h₀,
    metric_error hk (zero_le_one.trans hC) he h.ambient.unit (hmet x) le_rfl d.unit h₁,
    metric_error hk (zero_le_one.trans hC) he h.ambient.unit (hmet x)
      (le_add_of_nonneg_right (abs_nonneg _)) ((norm_neg _).trans hw) h₂⟩

end Curvature.Initial.SelectedGradientBounds
