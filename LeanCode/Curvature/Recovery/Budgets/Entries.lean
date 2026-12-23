import Curvature.Coulomb.TimeRecord.LeafSolution
import Curvature.LowReference.Potential
import Curvature.Recovery.Budgets.Product

/-!
# The normalized potential of a reference product

For Definition `st:fd179-1:prefix`. The potential of a reference product is a triple of matrix
fields in the coordinates `(t,x)` with mixed indices. Its restriction to the slab is a smooth triple
of matrices with skew lowered entries, and it is normalized on the leaves of the framed product:
`B ∈ L⁶`, `dB ∈ L²` and `-ΔB = curl A` on compact tests.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature

open Aggregation.CapInputs (hilbertMetric hilbertModel model_etale)
open Connection (Skew sign)
open Harmonic (X)
open Optical.Lapse (Framed)
open Optical.NormalizedPhase.Interval
open Recovery (curlA spatialTriple)
open Recovery.Budgets (hilbert_frame)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₂" => hilbertModel

namespace LowReference.JetData

variable {S Λ : ℝ} (D : JetData S Λ)

/-- The connection matrices in the Euclidean model are those in the coordinates `(t,x)`. -/
theorem euclidean_A (μ : Fin 4) (q : D.times × X) : D.euclidean.A μ q = D.A μ (incl q) :=
  (model_etale.A_map D.setting D.euclidean (hilbert_frame D.maximal) q μ).trans
    (Framed.setting_A (hm := D.maximal) μ q)

/-- The matrices `curl A` in the Euclidean model are those in the coordinates `(t,x)`. -/
theorem euclidean_curl (i : Fin 3) (α β : Fin 4) (q : D.times × X) :
    curlA D.euclidean i q α β = curl D.toFramed i (incl q) α β := by
  refine ((spatialTriple D.euclidean).curl_entry D.euclidean i α β q).trans ?_
  change _ = ∑ m, ∑ l, WeylArray.epsilon i m l * D.d D.spatial (m,l,α,β) (incl q)
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
    congrArg (WeylArray.epsilon i m l * ·) ?_
  have h₁ : (fun p => (spatialTriple D.euclidean).B l p α β) =
      ((fun z => D.A l.succ z α β) ∘ incl) ∘ id :=
    funext fun p => congrFun (congrFun (D.euclidean_A l.succ p) α) β
  have h₂ : SmoothScalar A ((fun z => D.A l.succ z α β) ∘ incl : D.times × X → ℝ) := by
    have h := D.setting.smooth_A l.succ α β
    have he : (fun p => D.setting.A l.succ p α β) = (fun z => D.A l.succ z α β) ∘ incl :=
      funext fun p => congrFun (congrFun (Framed.setting_A (hm := D.maximal) l.succ p) α) β
    exact he ▸ h
  rw [h₁]
  exact (model_etale.D_map D.setting D.euclidean (hilbert_frame D.maximal) q h₂.mdifferentiable
    m.succ).trans (Framed.setting_D (hm := D.maximal) (D.A_smooth l.succ α β) m.succ q)

end LowReference.JetData

namespace Recovery.Budgets.ReferenceProduct

variable {S : ℝ} (D : ReferenceProduct S)

/-- The normalized potential as a smooth triple of matrices with skew lowered entries. -/
def entries : Cartan.Potential A₂ (D.jet.times × X) where
  B i p := D.potential i (incl p)
  smooth i α β := by
    have h : SmoothScalar A ((fun z => D.potential i z α β) ∘ incl : D.jet.times × X → ℝ) :=
      smooth_scalar (Optical.Lapse.chart_slab (D.smooth i α β))
    exact model_etale.scalar h
  skew i p α β := by
    have hc : ∀ i, ∀ t ∈ Icc 0 S, Continuous fun x : X => D.potential i (t,x) :=
      fun i t ht => continuous_matrix fun α β => continuousOn_univ.mp
        ((D.smooth i α β).smoothOn.continuousOn.comp (by fun_prop) fun x _ => ⟨ht,mem_univ x⟩)
    have h := congrFun (congrFun (D.jet.potential_skew D.normalized hc i
      (Framed.incl_slab p)) β) α
    simpa [Matrix.diagonal_mul,Connection.lower] using h

theorem entries_apply (i : Fin 3) (q : D.jet.times × X) :
    D.entries.B i q = D.potential i (incl q) := rfl

/-- The potential is normalized on every leaf of the framed product. -/
theorem entries_normalized : D.framed.slab.Normalized D.entries := fun i α β s => by
  have hp := D.normalized s.val s.property i α β
  have hm : inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) (Diffeomorph.refl 𝓘(ℝ,X) X ∞)
      (inducedField 𝓘(ℝ,X) A₂ (D.framed.leaf s) (hilbertMetric D.jet.slabMetric)) =
        D.jet.leafMetric s.val := by
    refine Eq.trans ?_ ((D.framed.coordinates (D.framed.leaf s 0)).2.2 s)
    funext x
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    change inducedField 𝓘(ℝ,X) A₂ (D.framed.leaf s) (hilbertMetric D.jet.slabMetric) x
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) id x u) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) id x v) = _
    rw [mfderiv_id]
    rfl
  refine Coulomb.TimeRecord.weak_of_leafPoisson (D.jet.euclidean.spatial (D.framed.slab.level s))
    (Diffeomorph.refl 𝓘(ℝ,X) X ∞) (B := D.jet.toFramed) D.jet.one
    (D.jet.leaf_comparable s.property) s.property hm
    (D.framed.slab.leaf_smooth (D.entries.smooth i α β) s) ?_
  have h₁ (x : X) : curlA D.jet.euclidean i (D.framed.leaf s x) α β =
      LowReference.curl D.jet.toFramed i (s.val,x) α β :=
    (congrArg (fun q => curlA D.jet.euclidean i q α β) (D.framed_leaf s x)).trans
      (D.jet.euclidean_curl i α β (s,x))
  have h₂ (x : X) : D.entries.B i (D.framed.leaf s x) α β = D.potential i (s.val,x) α β :=
    congrArg (fun q => D.entries.B i q α β) (D.framed_leaf s x)
  refine Eq.mp (congrArg₂ (LowReference.LeafPoisson D.jet.toFramed s.val) ?_ ?_) hp
  · exact funext fun x => (h₁ x).symm
  · exact funext fun x => (h₂ x).symm

end Recovery.Budgets.ReferenceProduct

end Curvature
