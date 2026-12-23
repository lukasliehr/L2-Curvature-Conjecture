import Curvature.Geometry.SlabMetric.Basic
import Curvature.Measure.Coarea.SlabDivergence.Flat
import Curvature.Optical.ReferenceCut.Result
import Curvature.Exterior.Column.Physical.Basic
import Curvature.Strategy.NormalGraph.Parametrization
import Curvature.WaveAtlas.GluedCauchy

/-!
# The normal product of a slab metric

For `st:fd149-2:slab`. With the full levels of the time function as leaves the manifold `J × ℝ³`
is a temporal space, and the map `(τ,x) ↦ (τ,x)` on real times is its normal parametrization with
velocity `nT = ∂_t`, one-sided at the caps.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.SlabMetric

open Angular (Space)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Optical.ReferenceCut
open Temporal (Leaf inclusion)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] leafCharts leafManifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

variable {J : Time.Domain} (P : SlabMetric J)

/-- The normal velocity of the time function is `∂_t`. -/
theorem velocity_eq (q : J × Space) :
    dι q (normalVelocity A P.field (cutClock J) q) = ((1:ℝ),(0:Space)) := by
  rw [normalVelocity,map_smul,P.normal_eq,P.lapse_eq]
  exact Prod.ext (mul_inv_cancel₀ (P.n_pos (incl_mem q)).ne') (smul_zero _)

/-- The identity labels of the slices. The base time a is used outside of J only. -/
abbrev points (a : J) : ℝ × Space → J × Space := label (Diffeomorph.refl S₃ Space ∞) a

theorem points_mem (a : J) {r : ℝ} (hr : r ∈ J.carrier) (x : Space) :
    points a (r,x) = (⟨r,hr⟩,x) := label_mem _ a hr x

/-- The product with the identity labels is a normal product. -/
theorem label_product (a : J) :
    NormalLapse.Product (V := Space) A P.field J (cutClock J) (points a) where
  dimension := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  spatial := finrank_euclideanSpace_fin
  metric := P.lorentzian
  atlas := transitions
  clock := cut_clock
  timelike := P.timelike
  embedding := by
    rw [show (fun q : J × Space => points a (q.1,q.2)) = Prod.map id id from
      funext (label_coe _ a)]
    exact Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.id
  onto q := ⟨q,label_coe _ a q⟩
  level s hs x := by rw [points_mem a hs]; rfl
  chart χ hχ s hs x hx b hb := chart_rep _ a hχ hs hx hb
  velocity s hs x b hb := by
    obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp (J.preferred b.1).open_source
    have hv (r : ℝ) (hr : r ∈ J.carrier) :
        points a (r,x) ∈ (extChartAt A b).source ↔ r ∈ V := by
      rw [points_mem a hr,mem_source,← he]
      rfl
    have hi (r : ℝ) (hr : r ∈ J.carrier) : incl (points a (r,x)) = (r,x) := by
      rw [points_mem a hr]
      rfl
    rw [chartD_fwd hb,P.velocity_eq,hi s hs]
    have hd := ((fwd_smooth b).differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hs
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hV.mem_nhds ((hv s hs).mp hb))] with r hr hrV
    rw [chart_apply ((hv r hr).mpr hrV),hi r hr]
    rfl

/-- The product with its full levels is a temporal slab. -/
theorem leaf_temporal : Coarea.TemporalSlab (V := Harmonic.X) A P.field J (cutClock J)
    (Leaf J (cutClock J)) (inclusion J (cutClock J)) where
  dimension := P.temporal.dimension
  spatial := P.temporal.spatial
  metric := P.temporal.metric
  clock := P.temporal.clock
  timelike := P.temporal.timelike
  values := P.temporal.values
  interior := P.temporal.interior
  levels _ := Subtype.range_val
  embedding _ := Topology.IsEmbedding.subtypeVal
  smooth r := (ProductSlab.product_level r).smooth
  immersion r := (ProductSlab.product_level r).injective

/-- The product with the spatial coordinate on every level is a temporal space. -/
theorem space : Temporal.Space A P.field J (cutClock J) where
  slab := P.leaf_temporal
  onto := by
    ext r
    exact ⟨by rintro ⟨q,rfl⟩; exact q.1.property,fun hr => ⟨(⟨r,hr⟩,0),rfl⟩⟩
  atlas := transitions
  flatten r x := by
    obtain ⟨c,χ,hχ,-,hs,he⟩ := P.leaf_temporal.flatten transitions r x
    exact ⟨c,χ,hχ,hs,he⟩

theorem parametrization (a : J) :
    Temporal.Parametrization A P.field J (cutClock J) (points a) :=
  Strategy.NormalGraph.parametrization (P.label_product a)

section Cauchy

variable {P} {q : J × Space}

/-- The differential of the spatial coordinate. -/
theorem snd_deriv (q : J × Space) (v : TangentSpace A q) :
    mfderiv A S₃ (Prod.snd : J × Space → Space) q v = (dι q v).2 := by
  have h := mfderiv_comp_apply q
    ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Space)).contMDiff.mdifferentiable one_ne_zero (incl q))
    (incl_mdifferentiable q).mdifferentiableAt v
  refine h.trans ?_
  rw [mfderiv_eq_fderiv,fderiv_snd]
  rfl

variable {Λ N : ℝ} (hΛ : 0 < Λ) (hN : 0 ≤ N) (hn : ∀ p ∈ P.slab, P.n p ≤ N)
    (hh : ∀ p ∈ P.slab, ∀ v, Λ⁻¹ * ‖v‖^2 ≤ P.h p v v)

include hΛ hN hn hh

/-- The spatial speed of a future causal vector is at most `N√Λ` in the coordinates. -/
theorem speed_bound : Causal.SpeedBound A P.field (cutClock J) (euclideanField Space)
    (Prod.snd : J × Space → Space) (N * √Λ) := by
  intro q v hv
  have hq := incl_mem q
  have hp := P.n_pos hq
  have hc := hv.causal
  rw [field_apply,metric_apply] at hc
  have hd := hv.directed
  rw [field_apply,P.normal_eq,P.T_pair hq,neg_lt_zero] at hd
  have ht : 0 < (dι q v).1 := pos_of_mul_pos_right hd hp.le
  dsimp only
  rw [snd_deriv,ProductSlab.clock_deriv]
  change √(inner ℝ (dι q v).2 (dι q v).2) ≤ _
  rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  apply le_of_sq_le_sq _ (by positivity)
  have h₁ : Λ⁻¹ * ‖(dι q v).2‖^2 ≤ N^2 * (dι q v).1^2 := by
    refine (hh _ hq _).trans (le_trans (b := (P.n (incl q))^2 * (dι q v).1^2) (by linarith) ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (hn _ hq) 2) (sq_nonneg _)
  rw [mul_pow,mul_pow,Real.sq_sqrt hΛ.le,mul_right_comm,mul_comm]
  exact (inv_mul_le_iff₀ hΛ).mp h₁

/-- Every slice of the product over `[0,c]` is met exactly once by each inextendible causal
curve. -/
theorem cauchy {c : ℝ} (hJ : J.carrier = Icc 0 c) (r : J) :
    Causal.Cauchy A P.field (normal A P.field (cutClock J)) ((A).boundary (J × Space))
      (cutClock J) r.val :=
  Causal.closed_levels P.space hJ Exterior.Column.label_metric Exterior.Column.label_complete
    ((Homeomorph.setCongr hJ.symm).prodCongr (Homeomorph.refl Space)) (fun _ => rfl)
    contMDiff_snd (P.speed_bound hΛ hN hn hh) r

end Cauchy

end Curvature.SlabMetric
