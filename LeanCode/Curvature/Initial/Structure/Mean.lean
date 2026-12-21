import Curvature.Initial.Structure.Mean.Evolution

/-!
# Scalar equation for the regular level lapse

Part (f) of `st:initial-angular:structure`. The phase relation itself
gives a smooth representative for the normal component of the tensor
on the entire open set. This allows its derivative even without imposing
any regularity on its other components.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Tensor.WeightedContractions
namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)


def phaseOperator (s : ℝ) (f : M → ℝ) (x : level U u s) : ℝ :=
  normalAction g u f x.val - (lapse g u x.val)⁻¹ * D.leafLaplace s f x

def phaseSource (k : BilinearField I M) (p : M) : ℝ :=
  D.normSq p + normalAction g u (normalPart g k u) p +
    D.metric.ricciValue p (normal g u p) (normal g u p)

theorem normal_phase {p : M} (hp : p ∈ U) (k : BilinearField I M)
    (hphase : ∀ r ∈ U, D.mean r - normalPart g k u r = 1 - lapse g u r) :
    normalAction g u (normalPart g k u) p =
      normalAction g u D.mean p + normalAction g u (lapse g u) p := by
  have he : normalPart g k u =ᶠ[𝓝 p] (fun r => D.mean r - (1 - lapse g u r)) := by
    filter_upwards [D.open_set.mem_nhds hp] with r hr
    rw [← hphase r hr, sub_sub_cancel]
  have hd : mvfderiv I (normalPart g k u) p =
      mvfderiv I (fun r => D.mean r - (1 - lapse g u r)) p := he.mfderiv_eq
  have hm := (D.smooth_mean.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have ha := (D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun r => 1 - lapse g u r) p :=
    (mdifferentiableAt_const (c := (1 : ℝ))).sub ha
  unfold normalAction Curvature.act
  rw [hd, mvfderiv_fun_sub hm hb,
    mvfderiv_fun_sub mdifferentiableAt_const ha, mvfderiv_const, zero_sub, sub_neg_eq_add, add_apply]

theorem phase_eq (s : ℝ) (x : level U u s) (k : BilinearField I M)
    (hphase : ∀ r ∈ U, D.mean r - normalPart g k u r = 1 - lapse g u r)
    (hmean : normalAction g u D.mean x.val =
      -(lapse g u x.val)⁻¹ * D.leafLaplace s (lapse g u) x -
        D.normSq x.val - D.metric.ricciValue x.val (normal g u x.val) (normal g u x.val)) :
    D.mean x.val - normalPart g k u x.val = 1 - lapse g u x.val ∧
      D.phaseOperator s (lapse g u) x = D.phaseSource k x.val := by
  refine ⟨hphase _ x.property.1, ?_⟩
  rw [phaseOperator, phaseSource, D.normal_phase x.property.1 k hphase, hmean]
  ring

end Data
end Curvature.Initial.LocalLevels
