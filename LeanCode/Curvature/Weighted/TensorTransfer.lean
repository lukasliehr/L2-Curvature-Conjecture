import Curvature.Weighted.TensorWeights
import Curvature.Weighted.TensorChange.Ellipticity

/-!
# Images of weighted tensors and metric bounds

Lemma 133.7. The image fields are specified by their pullbacks.
Smoothness on the target, both uniform metric bounds and the two
weighted memberships follow from the source hypotheses.

See `st:fd204-1:tensor-weights`.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.TensorWeights

open Harmonic.MetricChange
open Extension.Ball.Density (D₁ D₂)
open RicciCoordinates (Mat)
open TensorChange (Comparable)

variable {Ω V : Region} {G K G' K' : X → Mat 3} {v : X → X} {J₀ W₀ : ℝ}

theorem tensor_weights (χ : OpenPartialHomeomorph X X)
    (hs : χ.source = (Ω : Set X)) (ht : χ.target = (V : Set X))
    (hy : EqOn (id+v) χ χ.source) (hz : ContDiffOn ℝ ∞ χ.symm χ.target)
    (hv : ContDiffOn ℝ ∞ v Ω) (hb : ∀ x ∈ Ω, ‖jac v x‖ ≤ 1/4)
    (hj : 1 ≤ J₀) (hw : 1 ≤ W₀) (hd : ∀ x ∈ Ω, |(fderiv ℝ (id+v) x).det| ≤ J₀)
    (hc : ∀ x ∈ Ω, W₀⁻¹ * weight x ≤ weight (x + v x) ∧ weight (x + v x) ≤ W₀ * weight x)
    (hG : ContDiffOn ℝ ∞ G Ω) (hK : ContDiffOn ℝ ∞ K Ω)
    (hsym : ∀ x ∈ Ω, (G x).IsSymm) (hell : ∀ x ∈ Ω, Comparable (G x) (1/2) (3/2))
    (he : ∀ x ∈ Ω, G' (x+v x) = ((jac (id+v) x)⁻¹)ᵀ * G x * (jac (id+v) x)⁻¹)
    (he' : ∀ x ∈ Ω, K' (x+v x) = ((jac (id+v) x)⁻¹)ᵀ * K x * (jac (id+v) x)⁻¹)
    (hg : MemWeighted Ω 2 (-1/2) (G-1)) (hk : MemWeighted Ω 1 (-3/2) K)
    (hg₃ : MemLp (D₁ G) 3 (vol Ω)) (hk₃ : MemLp K 3 (vol Ω))
    (hu₀ : MemLp (fun x => (weight x)⁻¹ • jac v x) 2 (vol Ω))
    (hu₁ : MemLp (D₁ (jac v)) 2 (vol Ω)) (hu₂ : MemLp (weight • D₂ (jac v)) 2 (vol Ω))
    (hu₃ : MemLp (D₁ (jac v)) 3 (vol Ω)) (hu₆ : MemLp (weight • D₁ (jac v)) 6 (vol Ω)) :
    (∀ y ∈ V, Comparable (G' y) (8/25) (8/3)) ∧
      MemWeighted V 2 (-1/2) (G'-1) ∧ MemWeighted V 1 (-3/2) K' := by
  have hh : EqOn (id+v) χ Ω := hs ▸ hy
  have hi : Change Ω V (id+v) J₀ W₀ := by
    refine ⟨(contDiffOn_id.add hv).differentiableOn (by simp),?_,?_,hj,hw,hd,hc⟩
    · exact (show InjOn χ Ω by rw [← hs]; exact χ.injOn).congr hh.symm
    · rw [hh.image_eq,← hs,χ.image_source_eq_target,ht]
  have hreg {A B : X → Mat 3} (hA : ContDiffOn ℝ ∞ A Ω)
      (heq : ∀ x ∈ Ω, B (x+v x) = ((jac (id+v) x)⁻¹)ᵀ * A x * (jac (id+v) x)⁻¹) :
      ContDiffOn ℝ ∞ B V := by
    rw [← ht]
    refine TensorChange.smooth_of_pull (v := v) (h := A) χ hz (hs.symm ▸ hv)
      (by rw [hs]; exact hb) (hs.symm ▸ hA) ?_
    intro x hx
    rw [← hy hx]
    exact heq x (hs.le hx)
  refine ⟨?_,transfer hi hv hb hG hK (hreg hG he) (hreg hK he') he he'
    (fun x hx => TensorChange.metric_bound (hsym x hx) (hell x hx))
    hg hk hg₃ hk₃ hu₀ hu₁ hu₂ hu₃ hu₆⟩
  intro y h
  have hy : y ∈ (id+v : X → X) '' (Ω : Set X) := hi.image.symm ▸ h
  obtain ⟨x,hx,rfl⟩ := hy
  change Comparable (G' (x+v x)) _ _
  rw [he x hx]
  exact TensorChange.transformed ((hv.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
    (by simp)) (hb x hx) (hell x hx)

end Curvature.Weighted.TensorWeights
