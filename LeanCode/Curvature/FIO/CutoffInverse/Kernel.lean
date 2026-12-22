import Curvature.FIO.Branch.Integral
import Curvature.FIO.Cubes.Comparison
import Curvature.Sobolev.Gradient

/-!
# The finite cutoff kernel

For `sc:fio:actual-inverse`, subtract the flat kernel before
integrating. The difference vanishes at zero and outside the
product of the fixed compact set and the frequency ball. Its
conjugate represents the row vector in the spectral Hilbert space.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO.CutoffInverse
open Branch (Data Sign)
open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Sobolev (pairing l2_norm_sq l2_sq_integrable)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (n : ℕ+)

def band (n : ℕ+) := closedBall (0:X) (2 * (n:ℝ))

def kernel (x ξ : X) :=
  (normalization : ℂ) * (e (d.Φ σ n x ξ) - e (Cubes.flat x ξ))

theorem measurable : Measurable (Function.uncurry (kernel d σ n)) :=
  measurable_const.mul ((Cubes.e_measurable.comp (d.measurable_Φ σ n)).sub
    (Cubes.e_measurable.comp Cubes.flat_measurable))

theorem kernel_zero (x : X) : kernel d σ n x 0 = 0 := by
  simp [kernel,Cubes.flat]

theorem exterior {x : X} (hx : x ∉ d.K) (ξ : X) : kernel d σ n x ξ = 0 := by
  rw [kernel,d.Φ_exterior σ _ hx,Cubes.flat,sub_self,mul_zero]

theorem high (x : X) {ξ : X} (hξ : ξ ∉ band n) : kernel d σ n x ξ = 0 := by
  have ht := (lt_of_not_ge (fun h => hξ (mem_closedBall_zero_iff.mpr h))).le
  rw [kernel,d.Φ_high σ n x ht,Cubes.flat,sub_self,mul_zero]

theorem normalization_pos : 0 < normalization := by unfold normalization; positivity

theorem kernel_le (x ξ : X) :
    ‖kernel d σ n x ξ‖ ≤ (band n).indicator (fun _ => 2 * normalization) ξ := by
  by_cases h : ξ ∈ band n
  · rw [indicator_of_mem h,kernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg normalization_pos.le,
      mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
      (by rw [Cubes.e_norm,Cubes.e_norm]; norm_num)) normalization_pos.le
  rw [indicator_of_notMem h,high d σ n x h,norm_zero]

theorem row_mem (x : X) : MemLp (fun ξ => star (kernel d σ n x ξ)) 2 volume := by
  have hm : Measurable (kernel d σ n x) :=
    (measurable d σ n).of_uncurry_left
  have hc : IsCompact (band n) := isCompact_closedBall _ _
  have hi := memLp_indicator_const (μ := volume) 2 hc.measurableSet (2*normalization)
    (Or.inr hc.measure_lt_top.ne)
  refine hi.mono (continuous_star.measurable.comp hm).aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [norm_star,Real.norm_eq_abs]
  exact (kernel_le d σ n x ξ).trans (le_abs_self _)

def row (x : X) : Scalar := (row_mem d σ n x).toLp _

theorem row_ae (x : X) : ⇑(row d σ n x) =ᵐ[volume] fun ξ => star (kernel d σ n x ξ) :=
  (row_mem d σ n x).coeFn_toLp

def mass (n : ℕ+) := (2 * normalization)^2 * volume.real (band n)
def envelope (d : Data) (n : ℕ+) := d.K.indicator (fun _ => mass n)
def cost (d : Data) (n : ℕ+) := 4 * (2 * π)^(-3:ℝ) * volume.real d.K * volume.real (band n)

theorem row_sq (x : X) : ‖row d σ n x‖^2 ≤ envelope d n x := by
  rw [l2_norm_sq]
  by_cases hx : x ∈ d.K
  · let c := (2 * normalization)^2
    have hc : IsCompact (band n) := isCompact_closedBall _ _
    have hi := (integrableOn_const (μ := volume) (C := c) hc.measure_lt_top.ne).integrable_indicator
      hc.measurableSet
    refine le_trans (integral_mono_ae (l2_sq_integrable _) hi ?_) ?_
    · filter_upwards [row_ae d σ n x] with ξ hξ
      rw [hξ,norm_star]
      by_cases h : ξ ∈ band n
      · rw [indicator_of_mem h]
        have hh := kernel_le d σ n x ξ
        rw [indicator_of_mem h] at hh
        exact pow_le_pow_left₀ (norm_nonneg _) hh 2
      rw [indicator_of_notMem h,high d σ n x h,norm_zero]
      norm_num
    rw [integral_indicator hc.measurableSet,setIntegral_const,smul_eq_mul,envelope,
      indicator_of_mem hx,mass,mul_comm]
  · rw [envelope,indicator_of_notMem hx]
    have he : row d σ n x = 0 := by
      apply Lp.ext
      refine (row_ae d σ n x).trans ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure X)] with ξ h
      rw [h,exterior d σ n hx,star_zero]
      rfl
    rw [he]
    simp

theorem envelope_integrable : Integrable (envelope d n) :=
  (integrableOn_const d.compact.measure_lt_top.ne).integrable_indicator d.compact.measurableSet

theorem envelope_integral : (∫ x, envelope d n x) = cost d n := by
  have he : normalization^2 = (2 * π)^(-3:ℝ) := by
    rw [normalization,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [envelope,integral_indicator d.compact.measurableSet,setIntegral_const,smul_eq_mul,
    mass,mul_pow,he,cost]
  ring

end Curvature.FIO.CutoffInverse
