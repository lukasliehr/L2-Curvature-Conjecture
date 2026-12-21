import Curvature.Graph.Rectangle.Derivative
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Uniform contraction on a rectangle

Lemma 28.11 (`st:graph-b:abstract`). The smooth conclusion for
`st:a15-graph:ordered` is separate from all differentiability-only
assertions. Local uniqueness identifies the implicit-function germs
with the same branch chosen on the uniform time interval.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology NNReal
noncomputable section

namespace Curvature.Graph.Rectangle

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a ρ C t : ℝ} {F : Domain E → Y} {J : E ≃L[ℝ] Y}

namespace Data

variable (h : Data a ρ C F J)

theorem smooth [CompleteSpace Y] (hf : ContDiffOn ℝ ∞ F (openSet E a ρ)) :
    ContDiffOn ℝ ∞ h.branch (Ioo (-(width a ρ C)) (width a ρ C)) := by
  apply isOpen_Ioo.contDiffOn_iff.mpr
  intro t ht
  have ht' := abs_lt.mpr ht
  let L := (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ E).symm.toContinuousLinearMap
  let p := (t,h.branch t)
  have hh := hf.contDiffAt ((openSet_open ..).mem_nhds (h.inside ht' (h.spec ht').1))
  have hs : ContDiffAt ℝ ∞ (F ∘ L) p := hh.comp p L.contDiff.contDiffAt
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  have hi : ((fderiv ℝ (F ∘ L) p).comp (ContinuousLinearMap.inr ℝ ℝ E)).IsInvertible := by
    have he : fderiv ℝ (F ∘ L) p = (fderiv ℝ F (pair t (h.branch t))).comp L :=
      ((hh.differentiableAt hn).hasFDerivAt.comp p L.hasFDerivAt).fderiv
    rw [he]
    exact (h.invertible ht').1
  have hc : ContinuousAt h.branch t := h.continuous.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hg : Tendsto (fun u => (u,h.branch u)) (𝓝 t) (𝓝 p) := continuousAt_id.prodMk_nhds hc
  refine (hs.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht,hg.eventually
    (hs.eventually_apply_eq_iff_implicitFunction hn hi)] with u hu he
  exact (he.mp ((h.root (abs_lt.mpr hu)).trans (h.root ht').symm)).symm

end Data

theorem rectangle (h : Data a ρ C F J) :
    ∃ v : ℝ → E, v 0 = 0 ∧
      (∀ t, |t| < width a ρ C → ‖v t‖ ≤ 2*C^2*|t| ∧ ‖v t‖ < radius ρ C ∧
        F (pair t (v t)) = 0 ∧ (∀ u, ‖u‖ ≤ radius ρ C → F (pair t u) = 0 → u = v t) ∧
        (Dy F t (v t)).IsInvertible ∧ ‖(Dy F t (v t)).inverse‖ ≤ 2*C) ∧
      (∀ t s, |t| < width a ρ C → |s| < width a ρ C → ‖v t - v s‖ ≤ 2*C^2*|t-s|) ∧
      ∀ t, |t| < width a ρ C → DifferentiableAt ℝ v t → DifferentiableAt ℝ v 0 →
        deriv v t = -(Dy F t (v t)).inverse (Dx F t (v t) 1) ∧ ‖deriv v t‖ ≤ 2*C^2 ∧
        ‖deriv v t - deriv v 0‖ ≤ C^2 * (1+2*C^2)^2 * |t| :=
  ⟨h.branch,h.vanish,fun _ ht => ⟨h.small ht,h.interior ht,h.root ht,fun _ => h.unique ht,
    h.invertible ht⟩,fun _ _ => h.lipschitz,fun _ => h.derivative⟩

end Curvature.Graph.Rectangle
