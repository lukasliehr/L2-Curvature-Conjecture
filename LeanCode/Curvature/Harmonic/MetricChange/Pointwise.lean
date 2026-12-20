import Curvature.Harmonic.MetricChange.Chain

/-!
# Pointwise error in changed coordinates

`st:fd019-3:metric-change`. The two derivatives of the conjugated
error contribute only the weighted first derivative of the error,
its second derivative, and terms linear in its uniform bound. The
constant below is chosen before the map, the metric and the domain.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

open Extension.Ball.Density
open RicciCoordinates (Mat)

variable {U : Set X} {g F : X → Mat 3} {Y : X → X} {K : ℝ} {χ : OpenPartialHomeomorph X X}

def pointConstant (K : ℝ) : ℝ := 1944 * K^6

theorem pointConstant_pos (hK : 1 ≤ K) : 0 < pointConstant K := by
  unfold pointConstant
  positivity

private theorem coefficient (hK : 1 ≤ K) {n : ℕ} (hn : n ≤ 6) {a : ℝ} (ha : a ≤ 1944) :
    a * K^n ≤ pointConstant K := by
  unfold pointConstant
  exact mul_le_mul ha (pow_le_pow_right₀ hK hn) (by positivity) (by norm_num)

/-- Collect the estimates for the inverse, the two products and the
chain rule, leaving the terms with different integrability separate. -/
private theorem collect {m j l e f : ℝ} (hK : 1 ≤ K)
    (hm : 0 ≤ m) (hj : 0 ≤ j) (hl : 0 ≤ l) (he : 0 ≤ e) (hf : 0 ≤ f) :
    let a := 3*K
    let b := a*(j*K)*a
    let c := (b*(j*K) + a*(l*K*K))*a + a*(j*K)*b
    let b' := b*m + a*(e*K)
    let c' := c*m + b*(e*K) + b*(e*K) + a*(f*K*K)
    let p := b'*a + a*m*b
    let q := c'*a + b'*b + b'*b + a*m*c
    a*m*a ≤ pointConstant K * m ∧
      3*p + 3*(q + 3*p*(j*K*K)) ≤ pointConstant K * ((1+j)*e + f + m*(j + j^2 + l)) := by
  intro a b c b' c' p q
  let C := pointConstant K
  constructor
  · rw [show a*m*a = 9*K^2*m by unfold a; ring]
    exact mul_le_mul_of_nonneg_right (coefficient hK (by decide) (by norm_num)) hm
  calc
    _ = 27*K^3*e + 405*K^5*(j*e) + 27*K^4*f +
        (162*K^4*(m*j) + 1944*K^6*(m*j^2) + 162*K^5*(m*l)) := by
      unfold p q b' c' c b a
      ring
    _ ≤ C*e + C*(j*e) + C*f + (C*(m*j) + C*(m*j^2) + C*(m*l)) := by
      gcongr <;> exact coefficient hK (by decide) (by norm_num)
    _ = _ := by unfold C; ring

/-- This version uses only the equality after composition, so it also
applies to any representative of the target error with that identity. -/
theorem pointwise_of_pull (hK : 1 ≤ K) (h : Data U Y g K)
    (hD : χ.source ⊆ U) (hy : EqOn Y χ χ.source) (hF : ContDiffOn ℝ ∞ F χ.target)
    (hp : EqOn (F ∘ Y)
      (fun x => ((jac Y x)⁻¹)ᵀ * error g Y x * (jac Y x)⁻¹) χ.source)
    (hm : errorSize U (error g Y) Y < ⊤) (x : X) (hx : x ∈ χ.source) :
    ‖F (Y x)‖ ≤ pointConstant K * (errorSize U (error g Y) Y).toReal ∧
    ‖D₁ F (Y x)‖ + ‖D₂ F (Y x)‖ ≤
      pointConstant K * envelope Y (error g Y) (errorSize U (error g Y) Y).toReal x := by
  let m := (errorSize U (error g Y) Y).toReal
  have h₀ : 0 ≤ m := ENNReal.toReal_nonneg
  have hk := zero_le_one.trans hK
  have hxu := hD hx
  have hn := h.openSet.mem_nhds hxu
  have hY := h.smooth.contDiffAt hn
  have hJ := smooth_jac h.openSet h.smooth
  have hE := smooth_error h.openSet h.metric h.smooth
  have hE₀ : ‖error g Y x‖ ≤ m := by
    refine continuous_bound h.openSet hE.continuousOn h₀ ?_ hxu
    rw [show m = _ from rfl, ENNReal.ofReal_toReal hm.ne]
    exact le_add_right (le_add_right le_rfl)
  have he := Bounds.of_arrays (hE.contDiffAt hn) hk hE₀
  have hj := Bounds.of_arrays (hJ.contDiffAt hn) hk (le_refl ‖jac Y x‖)
  have ha := hj.inv h.openSet hxu hJ (fun _ hz => h.det_ne hz) (h.jac_inv_bound hxu)
  have hB := ((ha.transposed.mul he).mul ha).congr
    (hp.eventuallyEq_of_mem (χ.open_source.mem_nhds hx))
  have hxy : Y x ∈ χ.target := by rw [hy hx]; exact χ.map_source hx
  obtain ⟨hb,hc⟩ := hB.recover (hF.contDiffAt (χ.open_target.mem_nhds hxy))
    hY (h.invertible x hxu) (h.inverse x hxu)
  have hbound := collect hK h₀ (norm_nonneg (D₁ (jac Y) x)) (norm_nonneg (D₂ (jac Y) x))
    (norm_nonneg (D₁ (error g Y) x)) (norm_nonneg (D₂ (error g Y) x))
  exact ⟨hB.value.trans hbound.1, (add_le_add hb hc).trans hbound.2⟩

theorem pointwise (hK : 1 ≤ K) (h : Data U Y g K)
    (hD : χ.source ⊆ U) (hy : EqOn Y χ χ.source)
    (hz : ContDiffOn ℝ ∞ χ.symm χ.target)
    (hm : errorSize U (error g Y) Y < ⊤) (x : X) (hx : x ∈ χ.source) :
    let F := changed g χ.symm - 1
    ‖F (Y x)‖ ≤ pointConstant K * (errorSize U (error g Y) Y).toReal ∧
    ‖D₁ F (Y x)‖ + ‖D₂ F (Y x)‖ ≤
      pointConstant K * envelope Y (error g Y) (errorSize U (error g Y) Y).toReal x :=
  pointwise_of_pull hK h hD hy (h.smooth_changed hD hz) (h.pull_error hD hy hz) hm x hx

end Curvature.Harmonic.MetricChange
