import Curvature.Initial.ScalarPackets
import Curvature.Initial.ScalarSigns.Input
import Curvature.Initial.RadialPlancherel

/-!
# The one-sided high shell

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). The lower
edge is Λ. Division by the radius and every fine angular cutoff
preserve this support, independently of the width used in the
original band estimates.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Topology Manifold ComplexConjugate
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


def Shell (Λ : ℝ) (f : D) : Prop :=
  ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc Λ (2*Λ) → f.val ξ = 0

namespace Shell
variable {Λ C : ℝ} {f : D} {h : Width} (hf : Shell Λ f)
include hf

theorem upper : BallSupport f (2*Λ) :=
  Filter.Eventually.mono hf fun _ he hu => he fun h => hu.not_ge h.2

theorem band (hΛ : 1 ≤ Λ) : f ∈ ScalarAssembly.band Λ 2 :=
  Filter.Eventually.mono hf fun _ he hn => he fun h => hn ⟨le_trans (by linarith) h.1,h.2⟩

theorem cut (Q : Fine C h) (i : Q.Z) : Shell Λ (Q.eta.cut i f) := by
  filter_upwards [hf,Q.eta.cut_ae i f] with ξ hs he ho
  rw [he,hs ho,smul_zero]

theorem divide (hΛ : 1 ≤ Λ) :
    ∃ g : D, Shell Λ g ∧ timesRadius g = f ∧ ‖g.val‖ ≤ Λ⁻¹ * ‖f.val‖ := by
  have hp := zero_lt_one.trans_le hΛ
  let B : Inversion.Band := ⟨Λ,2*Λ,hp,by linarith⟩
  let u : Inversion.Dstar := ⟨f.val,B,hf⟩
  let g := Bounds.annular (Inversion.radius.symm u)
  have he : ⇑g.val =ᵐ[volume] fun ξ => ‖ξ‖⁻¹ • f.val ξ := Inversion.inverse_ae u
  refine ⟨g,?_,?_,?_⟩
  · filter_upwards [he,hf] with ξ h₁ h₂ ho
    rw [h₁,h₂ ho,smul_zero]
  · apply Subtype.ext
    apply Lp.ext
    refine (timesRadius_ae g).trans ?_
    filter_upwards [he,Measure.ae_ne volume (0:Space)] with ξ h₁ h₂
    rw [Bounds.radial,h₁,smul_inv_smul₀ (norm_ne_zero_iff.mpr h₂)]
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he,hf] with ξ h₁ h₂
    rw [h₁,norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases hξ : Λ ≤ ‖ξ‖
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ hp hξ) (norm_nonneg _)
    rw [h₂ (fun hx => hξ hx.1),norm_zero,mul_zero,mul_zero]

end Shell

variable {C : ℝ} {h : Width} (Q : Fine C h)

theorem cut_angle (i : Q.Z) (f : D) :
    AngleSupport (Q.eta.cut i f) (closedBall i.val (C*h.val)) := by
  filter_upwards [Q.eta.cut_ae i f,Measure.ae_ne volume (0:Space)] with ξ he hz ho
  have hw : Q.eta.weight i (unit ξ) = 0 := by
    by_contra hn
    exact ho (Q.eta.support i (subset_tsupport _ hn))
  rw [he,ScalarAssembly.angular,if_neg hz,hw,zero_smul]

theorem cut_sum (f : D) : ∑ i, ‖(Q.eta.cut i f).val‖ ≤ 4 / h.val * ‖f.val‖ := by
  have hp := h.property.1
  apply le_of_sq_le_sq _ (by positivity)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Q.Z => (1:ℝ))
    (fun i => ‖(Q.eta.cut i f).val‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    mul_one] at hh
  refine hh.trans ((mul_le_mul Q.card_le (Q.eta.sum_cut_sq_le f) (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_pow,div_pow,div_eq_mul_inv]
  norm_num

end Curvature.Initial.ShellIntegration
