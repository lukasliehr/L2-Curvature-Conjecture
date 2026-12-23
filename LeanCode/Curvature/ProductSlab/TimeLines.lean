import Curvature.Cartan.Slab
import Curvature.Geometry.NormalLapse.Volume
import Curvature.Optical.ReferenceCut.Labels
import Curvature.ProductSlab.Frame

/-!
# Time lines and volumes of the maximal product

For `st:fd156-1:transport`. A window of the product with the identity labels is a normal product
in the sense of `NormalLapse.Product`, so maximality makes the slice volumes independent of time.
Along each time line the derivative of a smooth function is `n T f`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Optical.ReferenceCut

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S)

/-- The identity labels of the slices. -/
abbrev points (a : W.J) : ℝ × Space → W.J × Space := label (Diffeomorph.refl S₃ Space ∞) a

theorem velocity_eq (q : W.J × Space) :
    dι q (normalVelocity A (D.metric W) (cutClock W.J) q) = ((1:ℝ),(0:Space)) := by
  rw [normalVelocity,map_smul,D.normal_eq W q]
  exact Prod.ext (mul_inv_cancel₀ (D.n_pos W q).ne') (smul_zero _)

/-- A window with the identity labels is a normal product. -/
theorem label_product (a : W.J) :
    NormalLapse.Product (V := Space) A (D.metric W) W.J (cutClock W.J) (points W a) where
  dimension := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  spatial := finrank_euclideanSpace_fin
  metric := (D.setting W).metric
  atlas := transitions
  clock := cut_clock
  timelike := (D.setting W).timelike
  embedding := by
    rw [show (fun q : W.J × Space => points W a (q.1,q.2)) = Prod.map id id from
      funext (label_coe _ a)]
    exact Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.id
  onto q := ⟨q,label_coe _ a q⟩
  level s hs x := by rw [points,label_mem _ a hs]; rfl
  chart χ hχ s hs x hx b hb := chart_rep _ a hχ hs hx hb
  velocity s hs x b hb := by
    obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp (W.J.preferred b.1).open_source
    have hv (r : ℝ) (hr : r ∈ W.J.carrier) :
        points W a (r,x) ∈ (extChartAt A b).source ↔ r ∈ V := by
      rw [points,label_mem _ a hr,mem_source,← he]
      rfl
    have hi (r : ℝ) (hr : r ∈ W.J.carrier) : incl (points W a (r,x)) = (r,x) := by
      rw [points,label_mem _ a hr]
      rfl
    rw [chartD_fwd hb,D.velocity_eq W,hi s hs]
    have hd := ((fwd_smooth b).differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hs
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hV.mem_nhds ((hv s hs).mp hb))] with r hr hrV
    rw [chart_apply ((hv r hr).mpr hrV),hi r hr]
    rfl

theorem label_maximal (a : W.J) : (D.label_product W a).Maximal := by
  intro s x
  have hs := (D.label_product W a).slab
  have L : Connection.Level A S₃ (cutClock W.J) s.val (NormalLapse.leaf (points W a) s.val) :=
    ⟨chartExtensions_of_smooth contMDiff_id,hs.embedding s,hs.smooth s,
      chartExtensions_of_smooth (hs.smooth s),hs.immersion s,hs.levels s⟩
  exact Cartan.ReferenceSlab.trace_zero (C := D.setting W) L x

theorem measure_congr {g h : BilinearField S₃ Space} (hg : IsRiemannian S₃ g)
    (hh : IsRiemannian S₃ h) (he : g = h) :
    hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) =
      hh.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) := by
  subst he
  rfl

/-- The slice volumes of a maximal normal product do not depend on time. -/
theorem volume_constant (r s : W.J) : D.μ (D.time W r) = D.μ (D.time W s) := by
  have h := (D.label_product W r).volume_eq (EuclideanSpace.basisFun (Fin 3) ℝ)
    (D.label_maximal W r) r s
  have hl (u : W.J) : NormalLapse.Product.G A (D.metric W) (points W r) u.val =
      D.g (D.time W u) := by
    rw [← D.slice_metric W u,NormalLapse.Product.G,points,label_leaf _ r u.property]
    rfl
  have hm (u : W.J) : ((D.label_product W r).slice_metric u.property).toSmoothMetric.volumeMeasure
      (EuclideanSpace.basisFun (Fin 3) ℝ) = D.μ (D.time W u) :=
    measure_congr ((D.label_product W r).slice_metric u.property) (D.riemannian (D.time W u)) (hl u)
  rw [← hm r,← hm s]
  exact h

/-- The time line through x. -/
def timeLine (a : W.J) (x : Space) (τ : ℝ) : W.J × Space := points W a (τ,x)

theorem timeLine_mem (a : W.J) (x : Space) (r : W.J) : timeLine W a x r.val = (r,x) :=
  label_mem _ a r.property x

variable {f : W.J × Space → ℝ}

/-- The derivative of a smooth function along a time line, one-sided at the caps. -/
theorem timeLine_deriv (hf : SmoothScalar A f) (a : W.J) (x : Space) (r : W.J) :
    HasDerivWithinAt (fun τ => f (timeLine W a x τ))
      (D.n W (r,x) * (D.setting W).T f (r,x)) W.J.carrier r.val := by
  have he : ∀ τ ∈ W.J.carrier, incl (timeLine W a x τ) = (τ,x) := fun τ hτ => by
    rw [timeLine,points,label_mem _ a hτ]
    rfl
  have hr := he _ r.property
  have hs : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ,ℝ × Space) ∞ (incl ∘ timeLine W a x) W.J.carrier r.val :=
    ((contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun τ : ℝ => (τ,x)).contMDiff
      r.val).contMDiffWithinAt.congr he hr
  have h₁ := ((smooth_into hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  set L := mfderivWithin 𝓘(ℝ) A (timeLine W a x) W.J.carrier r.val with hL
  have h₂ : HasFDerivWithinAt (incl ∘ timeLine W a x) ((dι (timeLine W a x r.val)).comp L)
      W.J.carrier r.val := ((incl_mdifferentiable (timeLine W a x r.val)).comp_hasMFDerivWithinAt
    r.val h₁).hasFDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ W.J.carrier r.val :=
    uniqueDiffOn_Icc W.lt r.val r.property
  have h₃ : HasDerivWithinAt (fun τ : ℝ => (τ,x)) ((1:ℝ),(0:Space)) W.J.carrier r.val :=
    ((hasDerivAt_id r.val).prodMk (hasDerivAt_const r.val x)).hasDerivWithinAt
  have h₄ : dι (timeLine W a x r.val) (L 1) = ((1:ℝ),(0:Space)) :=
    hu.eq_deriv _ h₂.hasDerivWithinAt (h₃.congr he hr)
  have h₅ : L 1 = coordinate (1,0) (timeLine W a x r.val) := by
    apply (incl_invertible (timeLine W a x r.val)).injective
    rw [h₄]
    exact (dι_coordinate (1,0) _).symm
  have h₆ : HasFDerivWithinAt (fun τ => f (timeLine W a x τ))
      ((mvfderiv A f (timeLine W a x r.val)).comp L) W.J.carrier r.val :=
    (((hf.mdifferentiable (timeLine W a x r.val)).hasMFDerivAt).comp_hasMFDerivWithinAt
      r.val h₁).hasFDerivWithinAt
  refine h₆.hasDerivWithinAt.congr_deriv ?_
  change mvfderiv A f (timeLine W a x r.val) (L 1) = _
  rw [h₅,timeLine_mem,D.T_eq W f,← mul_assoc,mul_inv_cancel₀ (D.n_pos W _).ne',one_mul]

end Framed
end Curvature.ProductSlab
