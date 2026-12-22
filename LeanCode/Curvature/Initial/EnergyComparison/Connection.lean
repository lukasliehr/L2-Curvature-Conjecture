import Curvature.Initial.EnergyComparison.Basic

/-!
# Absorbing the connection in an L² gradient bound

For `st:active-inverse:selected:metric`, the multiplication estimate
uses the three-dimensional Sobolev constant at exactly one derivative.
The gradient representative can be any measurable function.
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

variable {F : X → One} {Y : X → Two}

theorem connection_smul (g : Field) (φ : X → ℝ) (F : X → One) :
    connection g (φ • F) = φ • connection g F := by
  funext x
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  change Gamma_mul g x (φ x • F x) i j = φ x • (Gamma_mul g x (F x) i j)
  rw [MetricCoefficients.Gamma_mul_apply,MetricCoefficients.Gamma_mul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ =>
    mul_smul_comm (φ x) (RicciCoordinates.Γ g k i j x:ℂ) (F x k)

theorem connection_ae (hg : Inversion.Metric g) (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (connection g F) volume :=
  MetricCoefficients.Gamma_mul_ae hg hF

theorem connection_product (hg : Inversion.Metric g) (hF : AEStronglyMeasurable F volume) :
    eLpNorm (connection g F) 2 volume ≤ eLpNorm (Gamma g) 3 volume * eLpNorm F 6 volume := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  let m := fun x => ‖Gamma g x‖
  have hm := (MetricCoefficients.Gamma_continuous hg).norm.aestronglyMeasurable (μ := volume)
  refine le_trans (b := eLpNorm (m • F) 2 volume) (eLpNorm_mono fun x => ?_) ?_
  · change ‖connection g F x‖ ≤ ‖m x • F x‖
    rw [norm_smul,show ‖m x‖ = ‖Gamma g x‖ from norm_norm _]
    exact MetricCoefficients.Gamma_mul_bound g x _
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2) hF hm).trans ?_
  rw [eLpNorm_norm]

theorem absorb {Y H : ℝ≥0∞} (hy : Y < ⊤) (hh : H < ⊤) (he : Y ≤ H + 1/4 * Y) :
    Y ≤ (4/3)*H := by
  have hl := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_add hh.ne (by finiteness)] at hl
  apply (ENNReal.toReal_le_toReal hy.ne (by finiteness)).mp
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_div] at hl ⊢
  linarith


variable (hg : Inversion.Metric g) (hη : η g ≤ 1/2)
    (hsmall : 9 * ENNReal.ofReal S₃ * n₁ (G g) ≤ 1/4)

include hg hη hsmall

theorem connection_small (hF : MemLp F 2 volume) (hY : MemLp Y 2 volume)
    (hw : HasWeakGradient ⊤ F Y) :
    eLpNorm (connection g F) 2 volume ≤ 1/4 * eLpNorm Y 2 volume := by
  have h₆ := (Sobolev.Homogeneous.h1_l6 ℂ (G := Y) hF hw.2
    (fun i => hY.eval_piLp i)).2.1
  refine (connection_product hg hF.1).trans ((mul_le_mul'
    (MetricCoefficients.Gamma_bound hg hη) h₆).trans ?_)
  rw [← mul_assoc,mul_right_comm (9:ℝ≥0∞)]
  exact mul_le_mul_left hsmall _

theorem connection_mem (hF : MemLp F 2 volume) (hY : MemLp Y 2 volume)
    (hw : HasWeakGradient ⊤ F Y) : MemLp (connection g F) 2 volume :=
  ⟨connection_ae hg hF.1,(connection_small hg hη hsmall hF hY hw).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hY.2)⟩

theorem covariant_of_weak {F : Covectors} {Y : Tensors} (hy : Weak F Y) :
    ∃ H, Covariant g F H := by
  have hm := connection_mem hg hη hsmall (Lp.memLp F) (Lp.memLp Y) hy
  let H := Y - hm.toLp _
  have he : ⇑Y =ᵐ[volume] ⇑H + connection g F := by
    filter_upwards [Lp.coeFn_sub Y (hm.toLp _),hm.coeFn_toLp] with x hx h'
    rw [Pi.add_apply,show H x = _ from hx,Pi.sub_apply,h',sub_add_cancel]
  refine ⟨H,hy.1,fun i => (hy.2 i).congr .rfl (ae_restrict_of_ae ?_)⟩
  exact he.mono fun _ hx => congrArg (fun z : Two => z i) hx

end Curvature.Initial.EnergyComparison
