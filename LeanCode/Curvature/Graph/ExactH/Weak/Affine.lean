import Curvature.Graph.ExactH.Basic
import Curvature.Graph.WeakCoordinates

/-!
# Affine expressions of a weak height Hessian

For `st:graph-a:exact-H`, an affine formula in the ordered Hessian
entries with continuous coefficients gives a local Lᵖ class. It is
independent of representatives and agrees with the pointwise formula
for a twice continuously differentiable height.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)
open Green (LocalLp)

variable {Ω : Opens X} {p : ℝ≥0∞} {f : X → ℝ} {A A' : X → Slope} {H H' : X → Hess}

theorem WeakTwo.with_classical_first (h : WeakTwo Ω p f A H) (hf : ContDiffOn ℝ 1 f Ω) :
    WeakTwo Ω p f (fderiv ℝ f) H :=
  ⟨.classical hf,h.second,h.hessian⟩

theorem WeakTwo.expression_congr (h : WeakTwo Ω p f A H) (h' : WeakTwo Ω p f A' H')
    (L : X → Hess → ℝ) :
    (fun x => L x (H x)) =ᵐ[volume.restrict (Ω : Set X)] (fun x => L x (H' x)) := by
  filter_upwards [h.unique h'] with x hx using congrArg (L x) hx

theorem WeakTwo.expression_classical (h : WeakTwo Ω p f A H) (hf : ContDiffOn ℝ 2 f Ω)
    (L : X → Hess → ℝ) :
    (fun x => L x (H x)) =ᵐ[volume.restrict (Ω : Set X)]
      (fun x => L x (fderiv ℝ (fderiv ℝ f) x)) :=
  h.expression_congr (.classical hf) L

theorem WeakTwo.affine_local (h : WeakTwo Ω p f A H) (L : X → Hess → ℝ)
    (c : Fin 3 → Fin 3 → X → ℝ) (hc : ∀ i j, ContinuousOn (c i j) Ω)
    (h₀ : ContinuousOn (fun x => L x 0) Ω)
    (he : ∀ x ∈ Ω, ∀ B, L x B =
      (∑ i, ∑ j, c i j x * B (axis i) (axis j)) + L x 0) :
    LocalLp volume Ω p (fun x => L x (H x)) := by
  intro K hk hK
  have hm : MemLp (fun x => ∑ i, ∑ j, c i j x * H x (axis i) (axis j)) p
      (volume.restrict K) :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      local_smul (h.second i j) (hc i j) K hk hK
  exact (hm.add (local_continuous h₀ K hk hK)).ae_eq
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => (he x (hk hx) (H x)).symm)

end Curvature.Graph
