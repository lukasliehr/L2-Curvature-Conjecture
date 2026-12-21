import Curvature.Graph.Intrinsic.Bounds.Envelope
import Curvature.Graph.CoefficientFormula

/-!
# Untraced second form in the working coordinate measure

The second-form part of `st:a15-induced:persistence` retains all
nine entries. Use the same envelope as for curvature at order
zero, including the square of the first jet.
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

open CoefficientFormula (hessianArray)
variable {f : X → ℝ}

set_option maxRecDepth 8192 in
theorem second_pointwise {x : X} (ht : f x ∈ Strip.times Z) (hx : x ∈ working Z.selection i)
    (hp : ‖fderiv ℝ f x‖ ≤ FirstJets.slope Z.c.C Z.c.a) :
    ‖second O α i f x‖ ≤ CoefficientFormula.cost Z *
      (‖hessianArray (fderiv ℝ (fderiv ℝ f) x)‖ + envelope O α i 0 x) := by
  unfold second
  refine (CoefficientFormula.secondForm_bound O α i (x := x) (t := f x)
    (p := fderiv ℝ f x) ht (Labels.working_sub Z.selection i hx) hp
    (fderiv ℝ (fderiv ℝ f) x)).trans (mul_le_mul_of_nonneg_left ?_
      (zero_le_one.trans (CoefficientFormula.cost_one Z)))
  rw [envelope,Pi.add_apply]
  linarith only [Envelopes.two_le_H O α i 1 x]

theorem second_bound (ht : ∀ x ∈ working Z.selection i, f x ∈ Strip.times Z)
    (hp : ∀ x ∈ working Z.selection i, ‖fderiv ℝ f x‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    {H : X → ℝ} (hm : AEStronglyMeasurable H (patch Z.selection i).μ)
    (he : ∀ᵐ x ∂(patch Z.selection i).μ, ‖hessianArray (fderiv ℝ (fderiv ℝ f) x)‖ = H x) :
    eLpNorm (second O α i f) 2 (patch Z.selection i).μ ≤ ENNReal.ofReal
      (CoefficientFormula.cost Z) * (eLpNorm H 2 (patch Z.selection i).μ + envelopeCost Z B 0) := by
  have hh : ∀ᵐ x ∂(patch Z.selection i).μ, ‖second O α i f x‖ ≤
      CoefficientFormula.cost Z * ‖(H + envelope O α i 0) x‖ := by
    filter_upwards [he,ae_restrict_mem (working Z.selection i).isOpen.measurableSet] with x hx hw
    refine (second_pointwise O α i (ht x hw) hw (hp x hw)).trans
      (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (CoefficientFormula.cost_one Z)))
    rw [hx,Pi.add_apply]
    exact Real.le_norm_self _
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 2).trans (mul_le_mul_right
    ((eLpNorm_add_le hm (envelope_continuous O α i 0).aestronglyMeasurable
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add le_rfl (envelope_bound O α i 0))) _)

theorem second_entry (hf : ContDiffOn ℝ 2 f (working Z.selection i))
    (ht : ∀ x ∈ working Z.selection i, f x ∈ Strip.times Z)
    (hp : ∀ x ∈ working Z.selection i, ‖fderiv ℝ f x‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    {x : X} (hx : x ∈ working Z.selection i) (a b : Fin 3) :
    second O α i f x (a,b) =
      CoefficientFormula.classicalEntry (metric O α i) (path O α i) f x a b := by
  have hs := Labels.working_sub Z.selection i
  exact secondForm_classical (FirstJets.metric_on O α i) (working Z.selection i).isOpen
    (CoefficientFormula.timelike_open O α i)
    ((Strip.path_smooth O α i).mono fun _ hz => hz.1)
    (fun z hz => FirstJets.path_mem_open O α i hz.1.1 z.2)
    (fun _ hz => hz.2) hf
    (fun y hy => ⟨⟨Strip.time_flow Z (ht y hy),trivial⟩,
      FirstJets.time_negative O α i (ht y hy) (hs hy)⟩)
    (fun y hy => FirstJets.induced_pos O α i (ht y hy) (hs hy) (hp y hy)) hx a b

end Curvature.Graph.Intrinsic
