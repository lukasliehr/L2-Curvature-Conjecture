import Curvature.Optical.Bootstrap.GraphPair.Inverse.Weak
import Curvature.Optical.Bootstrap.GraphSource.Bounds

/-!
# The first massive inverse of the incoming list

Step 1 of `st:fd113-1:graph-pair`. The unweighted flux controls the
order-one path in bulk. The weak trace controls the lower order at
every time, including the endpoints, by agreement of the two inverses.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff slab)
open Massive (W₁ block₁)
open Massive.Graph (Models lower_size)
open Massive.Slice (half)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

section Paths

variable {f : PlaneEvent → W₁} (hf : ClassicalPath (s := s) f)

include hf

theorem path_ae (t : Time s) : ⇑(slice volume f t) =ᵐ[volume] fun y => f (t,y) := by
  obtain ⟨v,_,he⟩ := hf
  rw [slice_of_ae (he t).symm]
  exact he t

theorem path_continuous : Continuous (fun t : Time s => slice volume f t) := by
  obtain ⟨v,hv,he⟩ := hf
  exact hv.congr fun t => (slice_of_ae (he t).symm).symm

theorem path_bulk (hs : ContDiffOn ℝ ∞ f (Planar.strip s)) :
    eLpNorm (fun t : Time s => slice volume f t) 2 (intervalMeasure s) =
      eLpNorm f 2 (slab s) := by
  have hm : AEStronglyMeasurable f (slab s) := by
    rw [Sharp.slab_closed]
    exact hs.continuousOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  rw [← Sharp.tx_two hm,GraphSource.tx_eq (x := fun t : Time s => slice volume f t) (path_ae hf)]

end Paths

def lambdaPath (t : Time s) : L2Class 2 W₁ := slice volume (GraphSource.incoming A) t

theorem lambdaPath_ae (t : Time s) :
    ⇑(lambdaPath A t) =ᵐ[volume] fun y => GraphSource.incoming A (t,y) :=
  path_ae (GraphSource.incoming_path A) t

theorem lambdaPath_continuous : Continuous (lambdaPath A) :=
  path_continuous (GraphSource.incoming_path A)

theorem lambdaPath_bulk :
    eLpNorm (lambdaPath A) 2 (intervalMeasure s) ≤ ENNReal.ofReal (GraphSource.fluxCost K₀ * η) :=
  (path_bulk (GraphSource.incoming_path A) (GraphSource.incoming_smooth A)).trans_le
    (GraphSource.incoming_bulk A)

def U₁ (t : Time s) : Hs 1 2 W₁ := (shift A M t).symm (lambdaPath A t)

theorem shift_U₁ (t : Time s) : shift A M t (U₁ A M t) = lambdaPath A t :=
  (shift A M t).apply_symm_apply _

theorem U₁_continuous : Continuous (U₁ A M) := by
  have hc := (inverse_strong A M).joint.comp (continuous_id.prodMk (lambdaPath_continuous A))
  unfold U₁
  simpa only [Function.comp_def,id_eq,ContinuousLinearEquiv.coe_coe] using hc

def bulkCost (K₀ : ℝ) := 2 * GraphSource.fluxCost K₀
def halfCost (K₀ : ℝ) := 2 * GraphSource.traceCost₁ K₀
def fourCost (K₀ : ℝ) := Sharp.PlaneSobolev.C (1/2) * halfCost K₀

theorem U₁_bulk :
    eLpNorm (U₁ A M) 2 (intervalMeasure s) ≤ ENNReal.ofReal (bulkCost K₀ * η) := by
  rw [bulkCost,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine le_trans ?_ (mul_le_mul_right (lambdaPath_bulk A) _)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (.of_forall fun t => (inverse_strong A M).bound t (lambdaPath A t)) _

theorem U₁_half (t : Time s) :
    ‖Hs.lower half.2.le (U₁ A M t)‖ₑ ≤ ENNReal.ofReal (halfCost K₀ * η) := by
  rw [U₁,← inverse_agreement,halfCost,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  have he := GraphSource.negative_le A t
  rw [GraphSource.negativeSize,← lower_size (by norm_num : (-(1/2):ℝ) ≤ 0)] at he
  refine le_trans ?_ (mul_le_mul_right he _)
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal ((halfInverse_strong A M).bound t _)

theorem U₁_four (t : Time s) :
    eLpNorm (Hs.physical zero_le_one (U₁ A M t)) 4 volume ≤ ENNReal.ofReal (fourCost K₀ * η) := by
  have he : Hs.physical half.1.le (Hs.lower half.2.le (U₁ A M t)) =
      Hs.physical zero_le_one (U₁ A M t) := by
    unfold Hs.physical
    simp only [ContinuousLinearMap.comp_apply,Hs.lower_trans]
  rw [← he,fourCost,mul_assoc,ENNReal.ofReal_mul (Sharp.PlaneSobolev.C_pos half).le]
  exact (Massive.Graph.Perturbation.four le_rfl _).trans
    (mul_le_mul_right (U₁_half A M t) _)

end Curvature.Optical.Bootstrap.GraphPair
