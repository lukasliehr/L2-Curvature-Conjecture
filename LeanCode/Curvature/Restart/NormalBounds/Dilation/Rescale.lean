import Curvature.Restart.NormalBounds.Chart
import Curvature.ClassicalLapse.InitialCharts.Derivatives
import Curvature.Weighted.Background.Volume

/-!
# Rescaling covariant arrays on the exterior

For Lemma 133.16 the scale is at least one, so once there are two
covariant slots the L² cost is at most one. A lapse differential
has only one slot and its cost is at most √R.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.NormalBounds

open Harmonic (metricMatrix)
open ClassicalLapse (Ω EndData InitialCharts arrayConstant chartArray)
open Extension.Classical (Wnorm MemW classicalPartial MatArray entries)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {a : ℕ} {f F : X → E}

def Scaled (R : ℝ) (a : ℕ) (f F : X → E) : Prop :=
  ∀ x ∈ exterior (2*R), f x = R⁻¹ ^ a • F (R⁻¹ • x)

theorem maps (hr : 0 < R) : MapsTo (fun x : X => R⁻¹ • x) (exterior (2*R)) (exterior 2) := by
  intro x hx
  change 2 < ‖R⁻¹ • x‖
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← div_eq_inv_mul,lt_div_iff₀ hr]
  exact hx

theorem Scaled.smooth (h : Scaled R a f F) (hr : 0 < R) (hf : ContDiffOn ℝ ∞ F (exterior 2)) :
    ContDiffOn ℝ ∞ f (exterior (2*R)) :=
  ((hf.comp (contDiffOn_id.const_smul _) (maps hr)).const_smul _).congr h

theorem Scaled.gradient (h : Scaled R a f F) (hr : 0 < R)
    (hf : ContDiffOn ℝ ∞ F (exterior 2)) :
    Scaled R (a+1) (classicalGradient f) (classicalGradient F) := by
  intro x hx
  rw [pow_succ]
  exact InitialCharts.scaled_gradient hf (maps hr) h hx

theorem Scaled.directions (h : Scaled R a f F) (hr : 0 < R)
    (hf : ContDiffOn ℝ ∞ F (exterior 2)) (l : List X) :
    Scaled R (a+l.length) (Sobolev.directional l f) (Sobolev.directional l F) := by
  intro x hx
  rw [pow_add]
  exact InitialCharts.scaled_directions hf (maps hr) h l x hx

theorem Scaled.classical (h : Scaled R a f F) (hr : 0 < R)
    (hf : ContDiffOn ℝ ∞ F (exterior 2)) (β : Index) :
    Scaled R (a+Weighted.degree β) (classicalPartial β f) (classicalPartial β F) := by
  simpa only [Sobolev.coordinateDirections_length,Weighted.degree,classicalPartial] using!
    h.directions hr hf (Sobolev.coordinateDirections β)

theorem Scaled.ordered (h : Scaled R a f F) (hr : 0 < R)
    (hf : ContDiffOn ℝ ∞ F (exterior 2)) (j : ℕ) :
    Scaled R (a+j) (D j f) (D j F) := by
  intro x hx
  refine PiLp.ext fun σ => ?_
  have he := h.directions hr hf (Weighted.directions σ) x hx
  rw [show (Weighted.directions σ).length = j by simp [Weighted.directions]] at he
  exact he

theorem Scaled.length (h : Scaled R a f F) (hr : 1 ≤ R) {x : X} (hx : x ∈ exterior (2*R)) :
    ‖f x‖ ≤ ‖F (R⁻¹ • x)‖ := by
  have hp := zero_lt_one.trans_le hr
  rw [h x hx,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr))

def factor (R : ℝ) (a : ℕ) := R ^ ((3:ℝ)/2 - a)

theorem factor_one (_hr : 0 < R) : factor R 1 = √R := by
  rw [factor,Real.sqrt_eq_rpow]
  norm_num

theorem factor_ge (hr : 1 ≤ R) (ha : 1 ≤ a) : factor R a ≤ √R := by
  have hp := zero_lt_one.trans_le hr
  rw [← factor_one hp,factor,factor]
  exact Real.rpow_le_rpow_of_exponent_le hr (by gcongr)

theorem factor_le (hr : 1 ≤ R) (ha : 2 ≤ a) : factor R a ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hr (by
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    linarith)

theorem factor_sq (hr : 0 < R) (a : ℕ) :
    factor R a ^ 2 = (R⁻¹ ^ a)^2 * ((R⁻¹)^3)⁻¹ := by
  rw [factor,Real.rpow_sub hr,Real.rpow_natCast,div_eq_mul_inv,← inv_pow,mul_pow,
    Real.rpow_div_two_eq_sqrt _ hr.le,Real.rpow_ofNat,pow_right_comm (√R),Real.sq_sqrt hr.le]
  rw [inv_pow,inv_pow,inv_pow,inv_inv,mul_comm]

theorem Scaled.lp_bound (h : Scaled R a f F) (hr : 0 < R) :
    lp (exterior (2*R)) f 2 ≤ ENNReal.ofReal (factor R a) * lp (exterior 2) F 2 := by
  let V := exterior (2*R)
  have he : f =ᵐ[vol V] R⁻¹ ^ a • (fun x => F (R⁻¹ • x)) :=
    (ae_restrict_mem V.isOpen.measurableSet).mono fun _ hx => h _ hx
  apply Weighted.le_of_sq_eNorm
  rw [lp,lp,eLpNorm_congr_ae he,eLpNorm_const_smul,
    Real.enorm_of_nonneg (by positivity : 0 ≤ R⁻¹ ^ a),mul_pow,mul_pow,
    Weighted.eLpNorm_two_sq,Weighted.eLpNorm_two_sq,← ENNReal.ofReal_pow
      (by unfold factor; positivity : 0 ≤ factor R a),factor_sq hr,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity : 0 ≤ R⁻¹ ^ a),mul_assoc]
  rw [Weighted.lintegral_dilate (inv_pos.mpr hr) _ (fun x => ‖F x‖ₑ ^ 2)]
  exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set (maps hr).image_subset) _) _

variable [FiniteDimensional ℝ E]

theorem Scaled.mem (h : Scaled R a f F) (hr : 0 < R) (hf : ContDiffOn ℝ ∞ F (exterior 2))
    {q : ℕ} (hm : MemW (exterior 2) q 2 F) : MemW (exterior (2*R)) q 2 f :=
  InitialCharts.scaled_mem (inv_pos.mpr hr) hf (maps hr) h hm

theorem Scaled.partial_bound (h : Scaled R a f F) (hr : 0 < R)
    (hf : ContDiffOn ℝ ∞ F (exterior 2)) (β : Index) :
    lp (exterior (2*R)) (Weighted.derivative (exterior (2*R)) β f) 2 ≤
      ENNReal.ofReal (factor R (a+Weighted.degree β)) *
      lp (exterior 2) (Weighted.derivative (exterior 2) β F) 2 := by
  letI := FiniteDimensional.complete ℝ E
  rw [lp,lp,eLpNorm_congr_ae (WaveAtlas.Spatial.derivative_formula (h.smooth hr hf) β),
    eLpNorm_congr_ae (WaveAtlas.Spatial.derivative_formula hf β)]
  exact (h.classical hr hf β).lp_bound hr

theorem Scaled.W (h : Scaled R a f F) (hr : 1 ≤ R) (ha : 2 ≤ a)
    (hf : ContDiffOn ℝ ∞ F (exterior 2)) (q : ℕ) :
    Wnorm (exterior (2*R)) q 2 f ≤ Wnorm (exterior 2) q 2 F := by
  refine Finset.sum_le_sum fun β _ => ?_
  refine (h.partial_bound (zero_lt_one.trans_le hr) hf β.val).trans ?_
  exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (factor_le hr (by omega)))

end Dilation
end Curvature.Restart.NormalBounds
