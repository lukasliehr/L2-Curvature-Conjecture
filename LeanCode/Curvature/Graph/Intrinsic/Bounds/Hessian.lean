import Curvature.Graph.Intrinsic.Bounds.Second
import Curvature.Graph.SmoothMap.Weak

/-!
# The label Hessian of a shifted graph

In `st:a15-induced:persistence`, the weak Hessian of the section
represents the classical Hessian of its smooth height after the
constant time shift. The weight is at least one, so the resulting
bound uses ordinary label volume.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Intrinsic
open Sobolev (axis)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (metric matrix path maximum)
open Labels (patch working extended)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type*} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z)

open scoped Curvature.Weighted.Elliptic
open Weighted.Elliptic (JacobiData)
open CoefficientFormula (hessianArray)
open SmoothMap (height rep)
open Weighted (hessian vol)
open Labels (read)

theorem second_length (Ω : Weighted.Region) (v : X → ℝ) (x : X) :
    ‖hessianArray (Graph.second Ω v x)‖ = ‖hessian Ω v x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Weighted.hessian_sq]
  simp only [hessianArray,WithLp.ofLp_toLp,second_axis]

variable [MeasurableSpace Y] [BorelSpace Y]
    (D : JacobiData Y) (he : D.endChart = Z.E.Φ) (hr : D.core.R₀ = Z.params.R)
    {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (d : D.Member (P.metric α) (P.k α)) (z : Rectangle.Domain (D.core.XSpace δ))

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

include he hr in
theorem hessian_agrees (hf : ContDiffOn ℝ 2 (height Z.selection D hd d i z)
    (working Z.selection i)) :
    let f := height Z.selection D hd d i z
    let v := read Z.selection i (rep D hd d z.snd)
    ∀ᵐ x ∂(patch Z.selection i).μ, ‖hessianArray (fderiv ℝ (fderiv ℝ f) x)‖ =
      ‖hessian (working Z.selection i) v x‖ := by
  intro f v
  have hw := SmoothMap.weak_height Z.selection D he hr hd d (Z.atlas P α).1 i z
  have heq := (WeakTwo.classical (p := 4) hf).unique hw
  filter_upwards [heq] with x hx
  exact (congrArg (fun H => ‖hessianArray H‖) hx).trans (second_length _ v x)

include he hr in
theorem hessian_bound :
    let v := read Z.selection i (rep D hd d z.snd)
    eLpNorm (hessian (working Z.selection i) v) 2 (patch Z.selection i).μ ≤
      ENNReal.ofReal (Labels.constant Z.selection D hd Z.c.C) * ‖z.snd‖ₑ := by
  intro v
  have h := Labels.chart_estimates Z.selection D he hr hd d (Z.atlas P α).1 z.snd
    (SmoothMap.rep_smooth D hd d _) (SmoothMap.rep_ae D hd d _) i
  have hh := h.1.trans (h.2.trans (mul_le_mul_left
    (SmoothMap.estimate_constant Z.selection D hd Z.c.C) _))
  refine le_trans ?_ (le_self_add.trans (le_add_self.trans hh))
  refine eLpNorm_mono fun x => ?_
  erw [Spaces.Patch.weighted,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg
    (zero_le_one.trans (Labels.weight_one Z.selection i x)) _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow
    (Labels.weight_one Z.selection i x) (by linarith [hd.2]))

end Curvature.Graph.Intrinsic
