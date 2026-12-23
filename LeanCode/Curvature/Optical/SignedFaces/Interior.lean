import Curvature.Connection.Temporal.VacuumChart
import Curvature.Hypersurface.Frames
import Curvature.Geometry.LapseEquation.Leaf
import Curvature.ProductSlab.Pullback
import Curvature.Strategy.Framed.Uniform

/-!
# The open part of a uniform normal product

For `st:fd149-2:faces`. The inclusion of `(0,S) × ℝ³` into the product `[0,S] × ℝ³` is a local
isometry with smooth local extensions. The open product is a normal foliation with the same unit
normal, gradients and second form, it is vacuum, and its leaves are maximal.
-/

open Filter Module Set Manifold IsManifold Bundle TopologicalSpace
open scoped Curvature.NormalFoliation ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.SlabMetric

open Angular (Space)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Connection.Temporal (slabFoliation slabFoliation_metric slabFoliation_T slabFoliation_second
  shape)
open ClosedData (times includeInterior)
open NormalFoliation (box box_atlas)
open BoundaryOptics (identity_atlas in_box box_linear)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,Space)
local notation "A₀" => 𝓘(ℝ,Event)
local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "ι" => ClosedData.includeInterior

variable {J : Time.Domain} (P : SlabMetric J) {c : ℝ} (hc : Ioo 0 c ⊆ J.carrier)

/-- The open slab as a subset of the closed slab. -/
def inner (p : times 0 c × Space) : J × Space := (⟨p.1.val,hc p.1.property⟩,p.2)

theorem incl_inner (p : times 0 c × Space) : incl (inner hc p) = ι p := rfl

theorem include_smooth : ContMDiff A₀ A₀ ∞ (ι : times 0 c × Space → Event) := fun p =>
  contMDiffAt_of_mem_maximalAtlas (box_atlas p.1 identity_atlas) (in_box p)

theorem include_deriv (p : times 0 c × Space) (v : TangentSpace A₀ p) :
    mfderiv A₀ A₀ (ι : times 0 c × Space → Event) p v = (v : Event) := by
  have h := box_linear (p := p) v
  rw [Atlas.differential_apply] at h
  exact h

theorem include_open : Topology.IsOpenEmbedding (ι : times 0 c × Space → Event) :=
  (isOpen_Ioo.isOpenEmbedding_subtypeVal).prodMap Topology.IsOpenEmbedding.id

theorem inner_smooth : ContMDiff A₀ A ∞ (inner hc) := fun p =>
  (smooth_into (D := univ) (f := inner hc) (x := p)
    (include_smooth p).contMDiffWithinAt).contMDiffAt univ_mem

theorem inner_deriv (p : times 0 c × Space) (v : TangentSpace A₀ p) :
    dι (inner hc p) (mfderiv A₀ A (inner hc) p v) = (v : Event) := by
  have h := mfderiv_comp_apply p (incl_smooth.mdifferentiable (by simp) (inner hc p))
    ((inner_smooth hc).mdifferentiable (by simp) p) v
  exact h.symm.trans (include_deriv p v)

theorem inner_etale : ProductSlab.Etale A₀ A (inner hc) where
  dim := rfl
  smooth := inner_smooth hc
  extensions p a b _ hb := by
    refine ⟨fwd b,ι '' (inner hc ⁻¹' (extChartAt A b).source),
      include_open.isOpenMap _ ((isOpen_extChartAt_source b).preimage (inner_smooth hc).continuous),
      ⟨p,hb,rfl⟩,(fwd_smooth b).contDiffOn,fun z _ hz => ?_,fun z _ hz => ?_⟩
    · obtain ⟨w,hw,he⟩ := hz
      have : w = z := include_open.injective he
      exact this ▸ hw
    · obtain ⟨w,hw,he⟩ := hz
      have : w = z := include_open.injective he
      exact (chart_apply (this ▸ hw)).symm
  invertible p := by
    have h : mfderiv A₀ A (inner hc) p = (dι (inner hc p)).inverse := by
      ext1 v
      apply (incl_invertible (inner hc p)).injective
      exact (inner_deriv hc p v).trans ((incl_invertible _).self_apply_inverse _).symm
    rw [h]
    exact (incl_invertible _).inverse

theorem inner_metric : inducedField A₀ A (inner hc) P.field = (slabFoliation P hc).metric := by
  funext p
  ext u v
  rw [inducedField_apply,field_apply,inner_deriv,inner_deriv]
  exact (slabFoliation_metric hc u v).symm

/-- The unit normal of the open slab. -/
theorem inner_T (p : times 0 c × Space) : mfderiv A₀ A (inner hc) p ((slabFoliation P hc).T p) =
    normal A P.field (cutClock J) (inner hc p) := by
  apply (incl_invertible (inner hc p)).injective
  exact (inner_deriv hc p _).trans ((slabFoliation_T hc p).trans (P.normal_eq (inner hc p)).symm)

/-- Gradients on the open slab. -/
theorem inner_gradient {f : J × Space → ℝ} (hf : SmoothScalar A f) (p : times 0 c × Space) :
    mfderiv A₀ A (inner hc) p (gradient A₀ (slabFoliation P hc).metric (f ∘ inner hc) p) =
      gradient A P.field f (inner hc p) := by
  rw [← P.inner_metric hc]
  exact (inner_etale hc).gradient P.lorentzian.toSmoothMetric hf p

/-- Derivatives along the unit normal on the open slab. -/
theorem inner_time {f : J × Space → ℝ} (hf : SmoothScalar A f) (p : times 0 c × Space) :
    act (slabFoliation P hc).T (f ∘ inner hc) p =
      mvfderiv A f (inner hc p) (normal A P.field (cutClock J) (inner hc p)) := by
  rw [act,(inner_etale hc).deriv hf.mdifferentiable,P.inner_T]

theorem inner_pair (p : times 0 c × Space) (u v : TangentSpace A₀ p) :
    (slabFoliation P hc).metric p u v =
      P.field (inner hc p) (mfderiv A₀ A (inner hc) p u) (mfderiv A₀ A (inner hc) p v) := by
  rw [← P.inner_metric hc,inducedField_apply]

variable {P} in
theorem foliation_vacuum (hv : P.lorentzian.toSmoothMetric.Vacuum) :
    (slabFoliation P hc).smooth.Vacuum := by
  intro p
  ext v
  refine ((slabFoliation P hc).smooth.ricciJet_map P.lorentzian.toSmoothMetric
    (inner_etale hc).mdiff (inner_etale hc).extensions rfl (fun p u v => P.inner_pair hc p u v)
      0 p v).trans ?_
  rw [hv (inner hc p)]
  rfl

/-- The mean curvature of the leaves in an orthonormal basis. -/
theorem foliation_mean (p : times 0 c × Space) (b : Basis (Fin 3) ℝ Space)
    (hb : ∀ i k, P.h (ι p) (b i) (b k) = if i = k then 1 else 0) :
    (slabFoliation P hc).H p = ∑ i, shape P (ι p) (b i) (b i) := by
  have h := ((slabFoliation P hc).embedded p.1).mean_eq_sum (p := p.2) b (by
    rw [(slabFoliation P hc).leaf_metric]
    exact hb)
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← (slabFoliation P hc).second_eq]
  exact slabFoliation_second hc p _ _

end Curvature.SlabMetric

namespace Curvature.Optical.Lapse.UniformProduct

open Angular (Space)
open Connection.Temporal (slabFoliation shape_apply)
open ClosedData (times includeInterior)

variable {S Λ : ℝ} (D : UniformProduct S Λ)

/-- The open product `(0,S) × ℝ³` as a normal foliation. -/
def base : NormalFoliation.Data (E := Space) (times 0 S) Space :=
  slabFoliation D.slabMetric (c := S) Ioo_subset_Icc_self

theorem base_vacuum : D.base.smooth.Vacuum :=
  SlabMetric.foliation_vacuum (P := D.slabMetric) (c := S) Ioo_subset_Icc_self D.setting_vacuum

theorem base_maximal (p : times 0 S × Space) : D.base.H p = 0 := by
  have ht : p.1.val ∈ Icc 0 S := Ioo_subset_Icc_self p.1.property
  let b : Basis (Fin 3) ℝ Space := (D.frameAt ht p.2).val
  have hb (i : Fin 3) : b i = (D.e i.succ (p.1.val,p.2)).2 := D.frameAt_apply ht p.2 i
  refine (SlabMetric.foliation_mean D.slabMetric (c := S) Ioo_subset_Icc_self p b
    (D.frameAt ht p.2).property).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (D.maximal (p.1.val,p.2) ⟨ht,mem_univ _⟩)
  rw [hb,shape_apply]
  exact (D.second_eq _ _ _).symm

end Curvature.Optical.Lapse.UniformProduct
