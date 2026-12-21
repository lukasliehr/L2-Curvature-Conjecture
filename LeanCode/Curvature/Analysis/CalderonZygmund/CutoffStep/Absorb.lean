import Curvature.Analysis.CalderonZygmund.CutoffStep.Cost
import Curvature.Analysis.CalderonZygmund.CutoffStep.Variable
import Curvature.Analysis.CalderonZygmund.Iteration

/-!
# Absorbing the coefficient error in the localized identity

For `st:cz-b:cutoff-step` apply the same mixed iteration to both
real and complex gradients after embedding in the complex spaces.
The array itself is assumed to belong only to L².
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.CutoffStep
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Frozen (Data trace curl Rows)

variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)


include h in
theorem absorb {p : ℝ} (hp : 2 ≤ p)
    {b : X → Mat 3 ℝ} (hm : AEStronglyMeasurable b volume)
    (hε : eLpNorm b ⊤ volume ≤ ENNReal.ofReal (Localization.ε p lam Λ))
    {v : Fin 3 → X → ℂ} {B E : X → Hessian}
    (hv : ∀ i, MemLp (v i) 2 volume) (hb : MemLp B 2 volume) (he : MemLp E 2 volume)
    (hd : Rows v (B+E)) (hs : ∀ x i j, B x (i,j) = B x (j,i))
    {f : X → ℂ} (ht : f - variableTrace b B = fun x => trace A (B x))
    (hf : MemLp f (ENNReal.ofReal p) volume) (hE : MemLp E (ENNReal.ofReal p) volume) :
    let M := ENNReal.ofReal (Localization.constant p lam Λ)
    MemLp B (ENNReal.ofReal p) volume ∧ eLpNorm B (ENNReal.ofReal p) volume ≤
      2 * M * eLpNorm f (ENNReal.ofReal p) volume +
      42 * M * ENNReal.ofReal Λ * eLpNorm E (ENNReal.ofReal p) volume := by
  have hp' : 1 < p := by linarith
  have hp₁ := (fact_one hp').out
  have hb' := variableTrace_bound (Localization.ε_pos h.positive p Λ).le hm hε
  have hf₂ : MemLp f 2 volume := by
    rw [sub_eq_iff_eq_add.mp ht]
    exact (Frozen.trace_mem A hb).add (hb' 2 B hb).1
  have hM := inverse_le h p
  have h₂ := (mul_le_mul_left hM _).trans (small h p)
  have hc := (inverse_mul h).trans (mul_le_mul_left hM _)
  have hQ₂ := (correction_bound h (by norm_num : (1:ℝ≥0∞) ≤ 2) (inverse_mul h)
    (fun f hf _ => h.action_two f hf) he he).1
  obtain ⟨hQp,hQ⟩ := correction_bound h hp₁ hc (h.action_p hp') he hE
  have hi : B =ᵐ[volume] h.action (f - variableTrace b B) + correction h E := by
    rw [ht]
    exact identity h hv hb he hd hs
  obtain ⟨hB,hB'⟩ := absorb_operator hp₁ ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    h₂ (small h p) h.action (variableTrace b) h.action_sub h.action_two
    (h.action_p hp') (variableTrace_sub b) hb' hb hf₂ hf hQ₂ hQp hi
  refine ⟨hB,hB'.trans ((mul_le_mul_right (add_le_add le_rfl hQ) _).trans_eq ?_)⟩
  ring

end Curvature.Elliptic.CZ.CutoffStep
