import Curvature.Initial.EnergyComparison.Connection
import Curvature.Sobolev.ThreeApproximation

/-!
# Recovering an L² Cartesian Hessian from the metric one

The weak product rule applies before the unrestricted Cartesian
gradient is known to be square integrable. The product with the
connection is bounded on each compact support, and the small
global coefficient absorbs its contribution. Upper bounds are
uniform on radii at least one.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.EnergyComparison
open Parabolic.Graph (Field)
open Inversion (X G η n₁)
open FIO (Scalar)
open FIO.Spectral (Energy)
open FIO.Homogeneous (Dot Hessian Partials)
open Sobolev (L2Class axis Gradient HasWeakGradient HasWeakDeriv S₃)
open MetricCoefficients (One Two Gamma Gamma_mul scalarNorm oneNorm twoNorm)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field}

open Sobolev (cutoffR cutoffR_smooth cutoffR_compact cutoffError cutoffGradientBound
  cutoffGradientBound_nonneg truncGradient)

variable {F : Covectors} {H : Tensors} {R : ℝ}

theorem cutoff_norm (R : ℝ) (x : X) : ‖cutoffR R x‖ ≤ 1 := by
  rw [cutoffR,Real.norm_of_nonneg (Sobolev.cutoff_nonneg _)]
  exact Sobolev.cutoff_le_one _

theorem error_mem (F : Covectors) (hR : 0 < R) : MemLp (cutoffError R F) 2 volume := by
  have hh := Sobolev.truncGradient_memLp (G := (0 : X → Two)) hR
    (Or.inr (Sobolev.memLp_radialQuotient (Lp.memLp F))) MemLp.zero
  simpa only [truncGradient,smul_zero,zero_add] using hh

theorem error_bound (F : Covectors) (hR : 0 < R) :
    eLpNorm (cutoffError R F) 2 volume ≤
      ENNReal.ofReal (R⁻¹ * cutoffGradientBound) * ‖F‖ₑ := by
  rw [Lp.enorm_def]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  refine .of_forall fun x => ?_
  rw [Sobolev.norm_cutoffError]
  exact mul_le_mul_of_nonneg_right (Sobolev.cutoffR_gradient_bound hR x) (norm_nonneg _)

theorem compact_connection (hg : Inversion.Metric g) (F : Covectors) (hR : 0 < R) :
    MemLp (cutoffR R • connection g F) 2 volume := by
  have hm := (cutoffR_smooth R).continuous.smul (MetricCoefficients.Gamma_continuous hg)
  have hk : HasCompactSupport (cutoffR R • Gamma g) := (cutoffR_compact hR).smul_right
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hm
  refine MemLp.of_le_mul (c := C) (Lp.memLp F)
    ((cutoffR_smooth R).continuous.aestronglyMeasurable.smul
      (connection_ae hg (Lp.memLp F).1)) (.of_forall fun x => ?_)
  have hb : ‖cutoffR R x • Gamma g x‖ ≤ C := hC x
  rw [norm_smul] at hb
  change ‖cutoffR R x • Gamma_mul g x (F x)‖ ≤ _
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (MetricCoefficients.Gamma_mul_bound g x (F x))
    (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem truncate_mem (hg : Inversion.Metric g) (F : Covectors) (H : Tensors) (hR : 0 < R) :
    MemLp (truncGradient R F (⇑H + connection g F)) 2 volume := by
  have hm : MemLp (cutoffR R) ⊤ volume :=
    (cutoffR_smooth R).continuous.memLp_of_hasCompactSupport (cutoffR_compact hR)
  rw [truncGradient,smul_add]
  exact (((Lp.memLp H).smul hm).add (compact_connection hg F hR)).add (error_mem F hR)

theorem truncate_tendsto (F : Covectors) (Y : X → Two) (x : X) :
    Tendsto (fun n : ℕ => truncGradient (n+1) F Y x) atTop (𝓝 (Y x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)] with n hn
  have hR : 0 < (n:ℝ)+1 := by positivity
  have ht : x ∉ Sobolev.annulus (n+1) :=
    fun h => (by linarith : ‖x‖ < (n:ℝ)+1).not_ge (Sobolev.mem_annulus.mp h).1
  change Y x = cutoffR (n+1) x • Y x + cutoffError (n+1) F x
  rw [cutoffR,Sobolev.cutoff_scaled_one hR (by linarith),one_smul,
    Sobolev.cutoffError_off hR F ht,add_zero]


variable (hg : Inversion.Metric g) (hη : η g ≤ 1/2)
    (hsmall : 9 * ENNReal.ofReal S₃ * n₁ (G g) ≤ 1/4)

include hg hη hsmall

theorem truncate_bound (hh : Covariant g F H) (hR : 0 < R) :
    eLpNorm (truncGradient R F (⇑H + connection g F)) 2 volume ≤
      4/3 * (‖H‖ₑ + ENNReal.ofReal (R⁻¹ * cutoffGradientBound) * ‖F‖ₑ) := by
  have hm : MemLp (cutoffR R) ⊤ volume :=
    (cutoffR_smooth R).continuous.memLp_of_hasCompactSupport (cutoffR_compact hR)
  have hc := truncate_mem hg F H hR
  have hu := connection_small hg hη hsmall ((Lp.memLp F).smul hm) hc
    (Sobolev.hasWeakGradient_truncation hh R)
  rw [connection_smul] at hu
  have hv : eLpNorm (cutoffR R • ⇑H) 2 volume ≤ ‖H‖ₑ := by
    rw [Lp.enorm_def]
    apply eLpNorm_mono
    intro x
    change ‖cutoffR R x • H x‖ ≤ _
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm R x)
  refine absorb hc.2 (by finiteness) ?_
  have h₁ : MemLp (cutoffR R • ⇑H) 2 volume := (Lp.memLp H).smul hm
  have h₂ := compact_connection hg F hR
  have h₃ := error_mem F hR
  refine le_trans ?_ (add_le_add (add_le_add hv (error_bound F hR)) hu)
  rw [truncGradient,smul_add,add_right_comm]
  exact (eLpNorm_add_le (h₁.add h₃).1 h₂.1 (by norm_num)).trans
    (add_le_add_left (eLpNorm_add_le h₁.1 h₃.1 (by norm_num)) _)

theorem recover (hh : Covariant g F H) : MemLp (⇑H + connection g F) 2 volume := by
  have he (n : ℕ) : eLpNorm (truncGradient (n+1) F (⇑H + connection g F)) 2 volume ≤
      4/3 * (‖H‖ₑ + ENNReal.ofReal cutoffGradientBound * ‖F‖ₑ) := by
    refine (truncate_bound hg hη hsmall hh (by positivity : 0 < (n:ℝ)+1)).trans ?_
    have hb := mul_le_of_le_one_left cutoffGradientBound_nonneg
      (inv_le_one_of_one_le₀ (by simp : 1 ≤ (n:ℝ)+1))
    gcongr
  have hlim := Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (.of_forall he)
    (fun n => (truncate_mem hg F H (by positivity : 0 < (n:ℝ)+1)).1)
    (.of_forall (truncate_tendsto F (⇑H + connection g F)))
  exact ⟨(Lp.memLp H).1.add (connection_ae hg (Lp.memLp F).1),hlim.trans_lt (by finiteness)⟩

theorem weak_of_covariant (hh : Covariant g F H) : ∃ Y, Weak F Y := by
  have hm := recover hg hη hsmall hh
  refine ⟨hm.toLp _,hh.1,fun i => (hh.2 i).congr .rfl (ae_restrict_of_ae ?_)⟩
  exact hm.coeFn_toLp.symm.mono fun _ hx => congrArg (fun z : Two => z i) hx

end Curvature.Initial.EnergyComparison
