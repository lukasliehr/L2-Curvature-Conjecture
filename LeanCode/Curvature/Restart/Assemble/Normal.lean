import Curvature.Geometry.NormalProduct
import Curvature.Introduction.Development.Basic

/-!
# From a labelled initial leaf to a development

Theorem 132.13. The normal trajectories start at the supplied
initial identification. Pulling back both fields there therefore
uses the original labels, irrespective of how those trajectories
change the other graph labels.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Restart
open Harmonic (X)
open Temporal (Leaf Space inclusion Parametrization ProductConclusion)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 650000

theorem develop (h : Space I g J.toDomain t) (ht : SmoothScalar I t)
    (hv : h.slab.metric.toSmoothMetric.Vacuum)
    (hc : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)
    (hf : ∀ s : J, (h.slab.slice_metric s).LengthComplete)
    (hm : ∀ s : J, ∀ p : Leaf J.toDomain t s,
      Initial.trace (h.slab.slice_metric s) (h.spacelike s).k p = 0)
    (hl : ∀ s : J, ∀ ε : ℝ, 0 < ε → ∃ K : Set (Leaf J.toDomain t s), IsCompact K ∧
      ∀ p : Leaf J.toDomain t s, p ∉ K → |lapse I g t p.val - 1| < ε)
    (e : D.M ≃ₘ^∞⟮S,S⟯ Leaf J.toDomain t ⟨0,J.zero⟩)
    (hg : inducedField S S e (inducedField S I (inclusion J.toDomain t ⟨0,J.zero⟩) g) = D.g)
    (hk : inducedField S S e (h.spacelike ⟨0,J.zero⟩).k = D.k) :
    ∃ (F : ℝ × D.M → M) (d : Development D I J g t (fun y => (e y).val) F),
      d.Smooth ∧ ProductConclusion I g J.toDomain t ⟨0,J.zero⟩ (fun y => (e y).val) F := by
  let s : J := ⟨0,J.zero⟩
  have hh := h.labelled_product ht hc e
  have P := hh.1
  have he : P.map s = ⇑e := funext fun y => Subtype.ext (hh.2.2.1 y)
  have hg' := P.metric_pullback h s
  have hk' := P.second_pullback h s
  rw [he] at hg' hk'
  exact ⟨h.labelled ht hc e,⟨h,hv,h.boundary_eq,hc,hf,hm,hl,P,hh.2.2.1,
    hg'.trans hg,hk'.trans hk⟩,ht,hh⟩

end Curvature.Restart
