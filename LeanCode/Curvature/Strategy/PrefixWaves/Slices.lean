import Curvature.ProductSlab.ArraySix
import Curvature.Strategy.Provisional.Normal
import Curvature.Strichartz.FixedFace.MixedTensors
import Curvature.Strichartz.FixedFace.Tensors

/-!
# The slice inequality on a labelled prefix

For `st:fd152-2:wave-norms`. The slices of the product with its labels carry the metrics `g(t)` of
the prefix, so a comparison `Λ⁻¹I ≤ g ≤ ΛI` is a comparison in the identity chart. The slice
inequality for compactly supported tensors of every valence holds with the constant
`(4/√3)Λ^{3/2}`, at every time including the two caps.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space)
open Optical.NormalizedPhase.Interval
open ProductSlab (Window)
open Provisional
open Strichartz.FixedFace (TensorSobolev compact_six)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The slice bound for tensors is monotone in the constant. -/
theorem tensorSobolev_mono {S : ℝ} {D : ProductSlab.Framed S} {W : Window S} {K K' : ℝ}
    (h : TensorSobolev D W K) (hK : K ≤ K') : TensorSobolev D W K' := fun r m l U hU hQ =>
  (h r m l U hU hQ).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hK) _)

variable {S d Λ : ℝ} (G : Geometry S d)

/-- The slices of the product with its labels carry the metrics of the prefix. -/
theorem labelled_form (r : G.labelled.full.J) (x v w : Space) :
    G.labelled.form G.labelled.full r x v w = G.g (r.val,x) v w :=
  G.toFramed.slice_metric (G.labelled.time G.labelled.full r) x v w

variable {G}

theorem labelled_comparable (hc : Compared G.toFramed Λ) (r : G.labelled.full.J) :
    CoordinateDensity.Comparable (d := 3) (G.labelled.g (G.labelled.time G.labelled.full r)) Λ :=
  fun x v => by
    have h := hc (r.val,x) ⟨r.property,mem_univ _⟩ v
    have he := labelled_form G r x v v
    exact ⟨h.1.trans_eq he.symm,he.trans_le h.2⟩

/-- The slice inequality for all compactly supported smooth tensors on every slice. -/
theorem tensorSobolev (hc : Compared G.toFramed Λ) :
    TensorSobolev G.labelled.toFramed G.labelled.full (Sobolev.S₃ * Λ ^ (3/2:ℝ)) := by
  rintro r m l U hU ⟨Q,hQ,h₀⟩
  exact compact_six (G.labelled.riemannian (G.labelled.time G.labelled.full r))
    (Diffeomorph.refl 𝓘(ℝ,Space) Space ∞) (EuclideanSpace.basisFun (Fin 3) ℝ) hc.one_le
    (by rw [ProductSlab.pullback_self]; exact labelled_comparable hc r) hU hQ h₀

end Curvature.Strategy.PrefixWaves
