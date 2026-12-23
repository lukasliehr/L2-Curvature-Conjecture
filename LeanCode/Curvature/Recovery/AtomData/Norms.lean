import Curvature.ProductSlab.Volume
import Curvature.Recovery.AtomData.Pulled
import Curvature.Recovery.AtomData.Sums

/-!
# The norms of the wave product and of the framed product

For Lemma `st:fd179-1:atoms`. The slices of the wave product are the leaves of the framed product
with the same volumes, and both lapses agree. On a closed interval of times the mixed norms and the
norm of `L²(dV)` of a scalar on the wave product are therefore its norms over the closed cut.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.AtomData

open Angular (Space)
open Connection (Setting)
open Harmonic (X volumeMeasure)
open Optical.NormalizedPhase.Interval
open ProductSlab (Window gradLen hessLen)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {Q : ProductSlab.Framed S}

/-- The closed cut with the times of a window -/
def cutOf (P : FramedProduct C 0 S Λ) (W : Window S) : ClosedCut P.J := ⟨W.a,W.b,W.lt.le,W.sub⟩

/-- The window with the times of a closed cut of positive length -/
def windowOf (K : ClosedCut P.J) (hK : K.left < K.right) : Window S := ⟨K.left,K.right,hK,K.subset⟩

theorem cutOf_windowOf (K : ClosedCut P.J) (hK : K.left < K.right) :
    cutOf P (windowOf K hK) = K := rfl

theorem place_slice (P : FramedProduct C 0 S Λ) (W : Window S) (r : W.J) :
    place P W ∘ slice r = P.leaf (timeOf P W r) := funext fun x => place_leaf P W r x

private theorem volume_congr {G G' : BilinearField 𝓘(ℝ,X) X} (hg : IsRiemannian 𝓘(ℝ,X) G)
    (hg' : IsRiemannian 𝓘(ℝ,X) G') (he : G = G') : volumeMeasure hg = volumeMeasure hg' := by
  subst he
  rfl

section Same

variable (h : SameProduct Q P) (W : Window S)
include h

/-- The slices of the wave product carry the volumes of the leaves. -/
theorem leaf_measure (r : W.J) :
    Q.μ (Q.time W r) = P.slab.leaves.measure (timeOf P W r) := by
  refine volume_congr (Q.riemannian (Q.time W r)) (C.spatial (P.slab.level (timeOf P W r))) ?_
  have hs : MDifferentiable 𝓘(ℝ,Space) A (slice r : Space → W.J × Space) := by
    exact (slice_smooth r).mdifferentiable (by simp)
  rw [← Q.slice_metric W r,(h.window W).metric,induced_comp (h.window W).etale.mdiff hs,place_slice]

/-- The slice norms of a scalar are its norms on the leaves. -/
theorem slice_norm (p : ℝ≥0∞) (u : M → ℝ) (r : W.J) : Q.norm W p (u ∘ place P W) r =
    P.slab.leaves.slice p (single u) (timeOf P W r) := by
  rw [ProductSlab.Framed.norm,leaf_measure h W r,slice_single]
  exact congrArg (eLpNorm · p _) (funext fun x => congrArg u (place_leaf P W r x))

/-- The mixed norms of a scalar over a window are its norms over the cut. -/
theorem mixed_norm (q p : ℝ≥0∞) (u : M → ℝ) : Q.mixed W q p (u ∘ place P W) =
    (P.slab.over (cutOf P W)).mixed q p (single u) := by
  rw [ProductSlab.Framed.mixed,funext (slice_norm h W p u)]
  rfl

/-- The norm of `L²(dV)` of a scalar over a window is its norm over the cut. -/
theorem bulk_norm {u : M → ℝ} (hu : Continuous u) : Q.total W 2 (u ∘ place P W) =
    (P.slab.over (cutOf P W)).bulk (single u) := by
  have hc : Continuous (u ∘ place P W) := hu.comp (h.window W).etale.smooth.continuous
  rw [ProductSlab.Framed.total,eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top,ENNReal.toReal_ofNat,Q.lintegral_vol W (hc.measurable.enorm.pow_const _),
    Leaves.bulk]
  refine congrArg (· ^ (1/2:ℝ)) (lintegral_congr fun r => ?_)
  rw [leaf_measure h W r]
  refine lintegral_congr fun x => ?_
  have hn : Q.n W (r,x) = lapse I g t (P.leaf (timeOf P W r) x) :=
    (congrFun (h.window W).lapse_map (r,x)).trans (congrArg (lapse I g t) (place_leaf P W r x))
  have he : ‖(u ∘ place P W) (r,x)‖ₑ =
      ‖DivCurl.arrayNorm (single u (P.leaf (timeOf P W r) x))‖ₑ := by
    rw [single_length,← Real.norm_eq_abs,enorm_norm,Function.comp_apply,place_leaf P W r x]
  rw [hn,he]
  rfl

/-- The norms of the slice Hessian, of `d(Tf)` and of `df` for the pullback of a function on a slice
of a window are the leaf norms of the function. -/
theorem entry_norms {f : M → ℝ} (hf : SmoothScalar I f) (r : W.J) :
    Q.norm W 2 (hessLen (Q.setting W) (f ∘ place P W)) r =
      P.slab.leaves.slice 2 (single (hessLen C f)) (timeOf P W r) ∧
    Q.norm W 2 (gradLen (Q.setting W) ((Q.setting W).T (f ∘ place P W))) r =
      P.slab.leaves.slice 2 (single (gradLen C (C.T f))) (timeOf P W r) ∧
    Q.norm W 2 (gradLen (Q.setting W) (f ∘ place P W)) r =
      P.slab.leaves.slice 2 (single (gradLen C f)) (timeOf P W r) := by
  have hw := h.window W
  refine ⟨?_,?_,?_⟩
  · rw [hw.hessLen_map hf]
    exact slice_norm h W 2 _ r
  · rw [hw.T_map hf,hw.gradLen_map (ProductSlab.smooth_T C hf)]
    exact slice_norm h W 2 _ r
  · rw [hw.gradLen_map hf]
    exact slice_norm h W 2 _ r

end Same

end Curvature.Recovery.AtomData
