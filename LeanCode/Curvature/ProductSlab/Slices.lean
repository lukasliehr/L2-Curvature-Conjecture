import Curvature.Connection.Setting.Basic
import Curvature.Optical.ReferenceCut.Result
import Curvature.ProductSlab.Pullback

/-!
# Time slices of the product of a closed interval and ℝ³

For `st:fd156-1:product` and `st:fd156-1:faces`. For any Lorentzian metric on the interval
product with timelike clock the slices `{r} × ℝ³` make the product a temporal slab. The levels
of the clock are embedded copies of ℝ³, and the inclusion of a smaller closed interval is an
affine map in the product charts with invertible differential, also at the new caps.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Optical.ReferenceCut
open Temporal (Leaf inclusion)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

variable {K J : Time.Domain}

theorem cut_etale (hK : K.carrier ⊆ J.carrier) : Etale A A (cut hK) :=
  ⟨rfl,cut_smooth hK,cut_extensions hK,cut_invertible hK⟩

/-- The differential of the clock is the time component. -/
theorem clock_deriv (q : J × Space) (v : TangentSpace A q) :
    mvfderiv A (cutClock J) q v = (dι q v).1 := by
  obtain ⟨a,ha,b,hb,h⟩ := J.proper
  have hc := (has_deriv (J := J) (F := Prod.fst) (q := q) (W := ℝ)
    differentiableWithinAt_fst).mfderiv
  rw [fderivWithin_fst (Optical.Slab.unique J.connected ⟨a,ha,b,hb,h.ne⟩ _ (incl_mem q))] at hc
  exact DFunLike.congr_fun hc v

theorem slice_injective (r : J) (x : Space) : Function.Injective (mfderiv S₃ A (slice r) x) := by
  intro v w h
  have hv := (slice_deriv r x v).symm.trans
    ((congrArg (dι (slice r x)) h).trans (slice_deriv r x w))
  exact congrArg Prod.snd hv

theorem product_interior (q : J × Space) :
    (A).IsInteriorPoint q ↔ cutClock J q ∈ interior J.carrier := by
  have hb := (J.interval_product (E := Space) (M := Space)).2.2.2
  have hq : (A).IsBoundaryPoint q ↔ q.1.val ∈ J.ends := by
    change q ∈ (A).boundary (J × Space) ↔ _
    rw [hb]
    exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,hq,J.ends_iff,
    ← J.mem_lowerEnd_iff,← J.mem_upperEnd_iff,not_or]
  exact (J.interior_iff q.1).symm

section Levels
attribute [local instance] leafCharts leafManifold

/-- Each level of the clock of the product is a smoothly embedded copy of ℝ³. -/
theorem product_level (r : J) :
    Connection.Level A S₃ (cutClock J) r.val (inclusion J (cutClock J) r) := by
  have he : inclusion J (cutClock J) r = slice r ∘ leafDiffeo r :=
    funext fun q => Prod.ext (Subtype.ext q.property) rfl
  have hs : ContMDiff S₃ A ∞ (inclusion J (cutClock J) r) :=
    he ▸ (slice_smooth r).comp (leafDiffeo r).contMDiff
  refine ⟨chartExtensions_of_smooth contMDiff_id,Topology.IsEmbedding.subtypeVal,hs,
    chartExtensions_of_smooth hs,fun q => ?_,?_⟩
  · rw [he,mfderiv_comp q ((slice_smooth r).mdifferentiable (by simp) (leafDiffeo r q))
      ((leafDiffeo r).contMDiff.mdifferentiable (by simp) q)]
    exact (slice_injective r _).comp
      ((leafDiffeo r).mfderivToContinuousLinearEquiv (by simp) q).injective
  · ext q
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun hq => ⟨⟨q,hq⟩,rfl⟩⟩

theorem product_levels (J : Time.Domain) : Connection.HasLevels A (cutClock J) := by
  rintro _ ⟨p,rfl⟩
  exact ⟨Space,inferInstance,S₃,inferInstanceAs (ChartedSpace Space (Leaf J (cutClock J) p.1)),
    inferInstanceAs (IsManifold S₃ ∞ (Leaf J (cutClock J) p.1)),product_level p.1⟩

end Levels

variable {G : BilinearField A (J × Space)}

/-- A product with a Lorentzian metric and timelike clock is a temporal slab with slices
`{r} × ℝ³`, also when the interval contains its endpoints. -/
theorem product_temporal (hG : IsLorentzian A G)
    (ht : ∀ q, clockSquare A G (cutClock J) q < 0) :
    Coarea.TemporalSlab (V := Space) A G J (cutClock J) (fun _ => Space) slice where
  dimension := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  spatial := finrank_euclideanSpace_fin
  metric := hG
  clock := (Coarea.scalar_contMDiff cut_clock).of_le (by simp)
  timelike := ht
  values q := q.1.property
  interior := product_interior
  levels r := by
    ext q
    refine ⟨?_,fun h => ⟨q.2,Prod.ext (Subtype.ext (Eq.symm h)) rfl⟩⟩
    rintro ⟨x,rfl⟩
    rfl
  embedding := slice_embedding
  smooth := slice_smooth
  immersion := slice_injective

/-- The metric of a slice of the smaller product is the metric of the same slice. -/
theorem slice_cut (hK : K.carrier ⊆ J.carrier) (r : K) :
    inducedField S₃ A (slice r) (inducedField A A (cut hK) G) =
      inducedField S₃ A (slice (K.inclusion hK r)) G := by
  funext x
  ext u v
  have h := mfderiv_comp x ((cut_smooth hK).mdifferentiable (by simp) (slice r x))
    ((slice_smooth r).mdifferentiable (by simp) x)
  have he (w : TangentSpace S₃ x) : mfderiv A A (cut hK) (slice r x) (mfderiv S₃ A (slice r) x w) =
      mfderiv S₃ A (slice (K.inclusion hK r)) x w := (DFunLike.congr_fun h w).symm
  exact congrArg₂ (fun v w => G (cut hK (slice r x)) v w) (he u) (he v)

end Curvature.ProductSlab
