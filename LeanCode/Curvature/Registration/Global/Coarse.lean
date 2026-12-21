import Curvature.Registration.Global.Coarse.Local
import Curvature.Registration.Family.Member

/-!
# Coarse distance comparison for a registered family

Lemma 120.23 (`st:global-maximal:coarse`). Apply the local estimate
on a chart covering the terminal image of the first point, then the
approximate-segment argument with the same constants on the whole
leaf. Time differences also allow a positive starting time.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family.Overlap
open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    {W : StripWindow K v₀} {F : FamilyConstants} {A : SignedReference s cStar Cext M η}
    {ι : Type*} {I : ι → Base W F A} (h : Overlap I)
include h

theorem coarse {cΩ : ℝ} (hc : 0 < cΩ) (ht : W.b.val-W.a.val ≤ cΩ * W.r)
    (p q : W.Original W.a) :
    W.dist W.b (W.transport W.a W.b p) (W.transport W.a W.b q) ≤
      F.C₁ cΩ * W.dist W.a p q + F.C₂ * (W.b.val-W.a.val) := by
  letI := W.connected W.a
  letI := W.connected W.b
  letI := (W.dev.space.slab.slice_metric W.a).metric
  letI := (W.dev.space.slab.slice_metric W.b).metric
  refine F.chain (W.dev.space.slab.slice_metric W.a).approximate_segments
    (W.transport W.a W.b) W.scale W.gap hc ht ?_ p q
  intro x y he
  obtain ⟨i,hi⟩ := h.covers (W.transport W.a W.b x)
  exact (I i).G.local_coarse x y hi he

theorem coarse_zero {cΩ : ℝ} (hc : 0 < cΩ) (h₀ : W.a.val = 0)
    (ht : W.b.val ≤ cΩ * W.r) (p q : W.Original W.a) :
    W.dist W.b (W.transport W.a W.b p) (W.transport W.a W.b q) ≤
      F.C₁ cΩ * W.dist W.a p q + F.C₂ * W.b.val := by
  have he : W.b.val - W.a.val = W.b.val := by rw [h₀,sub_zero]
  exact (h.coarse hc (he.trans_le ht) p q).trans_eq (by rw [he])

end Curvature.Registration.Family.Overlap
