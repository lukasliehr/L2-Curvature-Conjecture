import Curvature.Weighted.Elliptic.Forward.Partition
import Curvature.Weighted.Elliptic.Forward.Core

/-!
# Forward estimate at the central weight

For Theorem 16.25(1), the comparison coefficients depend only on
the fixed atlas, the chart ellipticity, the two metric sizes and
the weighted L² norm of the potential. Each measure comparison
uses just the support of the corresponding partition function.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace CoreAtlas
variable (A : CoreAtlas M) (Λ : ℝ) (Q G W : ℝ≥0∞)

def physicalCost (q : A.Index) := ENNReal.ofReal (Λ ^ (3/4:ℝ)) *
  (A.weight_ratio q 1).choose * A.laplaceCost Λ Q G q * pieceCost

def forwardCost :=
  1 + A.sourceCost Λ (-5/2) * ((∑ q, A.physicalCost Λ Q G q) + A.centralCost Λ * W)

theorem forwardCost_pos : 0 < A.forwardCost Λ Q G W := zero_lt_one.trans_le le_self_add

theorem forwardCost_finite {Q G W : ℝ≥0∞} (hQ : Q < ⊤) (hG : G < ⊤) (hW : W < ⊤) :
    A.forwardCost Λ Q G W < ⊤ := by
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.mul_lt_top
    (A.sourceCost_finite _ _) (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr ?_,
      ENNReal.mul_lt_top (A.centralCost_finite _) hW⟩)⟩
  exact fun q _ => ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (A.weight_ratio q 1).choose_spec.1)
    (A.laplaceCost_finite Λ hQ hG q)) pieceCost_finite

end CoreAtlas

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {u V : M → ℝ}

theorem partOp_restrict (hu : LocalScalar 2 u) (q : A.Index) :
    eLpNorm (A.w * A.partOp u q) 2 A.μ =
      eLpNorm (A.w * A.partOp u q) 2 (A.μ.restrict (tsupport (A.ζ q))) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport _).measurableSet]
  apply eLpNorm_congr_ae
  filter_upwards [A.partOp_support hu q] with p hp
  by_cases hs : p ∈ tsupport (A.ζ q)
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs,Pi.mul_apply,hp hs,mul_zero]

theorem partOp_bound (hu : A.MemScalar 2 (-1/2) u) (q : A.Index) :
    eLpNorm (A.w * A.partOp u q) 2 A.μ ≤
      A.physicalCost A.Λ A.Qg A.Gc q * A.scalarNorm 2 (-1/2) u := by
  let c := A.chart q
  let S := c '' tsupport (A.ζ q)
  let d := Geometric.laplace ⊤ (metricMatrix c g) (A.scalarPiece u q)
  let C := (A.weight_ratio q 1).choose
  have hc : C < ⊤ := (A.weight_ratio q 1).choose_spec.1
  have hx : eLpNorm ((A.w * A.partOp u q) ∘ c.symm) 2 (volume.restrict S) ≤
      C * eLpNorm (fun x => A.coordinateWeight q x * d x) 2 (volume.restrict S) := by
    rw [← ENNReal.coe_toNNReal hc.ne]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
    filter_upwards [ae_restrict_mem (A.closed_image q).measurableSet,
      (A.partOp_chart hu.1 q).filter_mono (ae_mono (Measure.restrict_mono_set _ (A.image_target q)))]
      with x hx hd
    have ht : c.symm x ∈ tsupport (A.ζ q) := by
      obtain ⟨p,hp,rfl⟩ := hx
      rwa [show c.symm (A.chart q p) = p from c.left_inv (A.support_source q hp)]
    have hw := ((A.weight_ratio q 1).choose_spec.2 _ ht).1
    rw [show A.chart q (c.symm x) = x from c.right_inv (A.image_target q hx),
      Real.rpow_one,Real.rpow_one] at hw
    change ‖A.w (c.symm x) * (A.partOp u q ∘ c.symm) x‖ₑ ≤
      ↑C.toNNReal * ‖A.coordinateWeight q x * d x‖ₑ
    rw [hd,Pi.neg_apply,enorm_mul,enorm_neg,enorm_mul,ENNReal.coe_toNNReal hc.ne,
      ← mul_assoc,Real.enorm_of_nonneg (A.w_pos _).le,
      Real.enorm_of_nonneg (A.coordinateWeight_pos _ _).le]
    exact mul_le_mul_left hw _
  have hh := (((A.comparison q).mono (A.support_source q)).scalar hg (A.atlas q)
    (isClosed_tsupport _).measurableSet.nullMeasurableSet (A.w * A.partOp u q) 2).1
  rw [show 3/(2*(2:ℝ≥0∞).toReal)=3/4 by norm_num] at hh
  rw [A.partOp_restrict hu.1]
  refine (hh.trans (mul_le_mul_right (hx.trans (mul_le_mul_right (A.laplace_piece hu q) _)) _)).trans_eq ?_
  simp only [CoreAtlas.physicalCost,C,mul_assoc]

theorem laplace_sum_bound (hu : A.MemScalar 2 (-1/2) u) :
    eLpNorm (A.w * operator hg 0 u) 2 A.μ ≤
      (∑ q, A.physicalCost A.Λ A.Qg A.Gc q) * A.scalarNorm 2 (-1/2) u := by
  rw [eLpNorm_congr_ae (EventuallyEq.rfl.mul (A.partOp_sum hu.1)),Finset.mul_sum,Finset.sum_mul]
  exact (eLpNorm_sum_le (fun q _ => A.w_smooth.continuous.aestronglyMeasurable.mul
    (A.partOp_measurable hu.1 q)) (by norm_num)).trans
      (Finset.sum_le_sum fun q _ => A.partOp_bound hu q)

theorem height_le (hu : A.MemScalar 2 (-1/2) u) :
    ∀ᵐ p ∂A.μ, ‖u p‖ₑ ≤ A.centralCost A.Λ * A.scalarNorm 2 (-1/2) u := by
  obtain ⟨v,⟨_,he,hv,_⟩,_⟩ := A.central_embedding hu
  filter_upwards [he] with p hp
  have h₀ : A.height (-1/2) v ≤ A.centralNorm u v :=
    le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add))
  rw [← hp]
  refine le_trans ?_ ((le_iSup (fun x => ENNReal.ofReal (A.w x ^ (-(-1/2:ℝ))) * ‖v x‖ₑ)
    p).trans (h₀.trans hv))
  exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr
    (Real.one_le_rpow (A.w_one _) (by norm_num)))

theorem potential_bound (V : M → ℝ) (hu : A.MemScalar 2 (-1/2) u) :
    eLpNorm (A.w * (V * u)) 2 A.μ ≤
      A.centralCost A.Λ * eLpNorm (fun p => A.w p * V p) 2 A.μ * A.scalarNorm 2 (-1/2) u := by
  let C := A.centralCost A.Λ * A.scalarNorm 2 (-1/2) u
  have hc : C < ⊤ := ENNReal.mul_lt_top (A.centralCost_finite _) hu.2
  rw [mul_right_comm]
  change _ ≤ C * _
  rw [← ENNReal.coe_toNNReal hc.ne]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
  filter_upwards [A.height_le hu] with p hp
  rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,enorm_mul,ENNReal.coe_toNNReal hc.ne,mul_comm]
  exact mul_le_mul_left hp _

theorem weighted_bound (hV : A.Potential V) (hu : A.MemScalar 2 (-1/2) u) :
    eLpNorm (fun p => A.w p * operator hg V u p) 2 A.μ ≤
      ((∑ q, A.physicalCost A.Λ A.Qg A.Gc q) +
        A.centralCost A.Λ * eLpNorm (fun p => A.w p * V p) 2 A.μ) * A.scalarNorm 2 (-1/2) u := by
  change eLpNorm (A.w * operator hg V u) 2 A.μ ≤ _
  rw [eLpNorm_congr_ae (EventuallyEq.rfl.mul (operator_potential hg V hu.1)),mul_add,add_mul]
  have hw := A.w_smooth.continuous.aestronglyMeasurable (μ := A.μ)
  exact (eLpNorm_add_le (hw.mul (operator_measurable hg (fun _ _ _ => MemLp.zero) hu.1))
    (hw.mul (hV.smooth.continuous.aestronglyMeasurable.mul (hu.1.measurable hg)))
    (by norm_num)).trans (add_le_add (A.laplace_sum_bound hu) (A.potential_bound V hu))

theorem forward (hV : A.Potential V) (hu : A.MemScalar 2 (-1/2) u) :
    A.MemScalar 0 (-5/2) (operator hg V u) ∧
    A.scalarNorm 0 (-5/2) (operator hg V u) ≤
      A.forwardCost A.Λ A.Qg A.Gc (eLpNorm (fun p => A.w p * V p) 2 A.μ) *
        A.scalarNorm 2 (-1/2) u := by
  have hm := operator_measurable hg (A.source_local hV.weighted).1 hu.1
  have hh := A.source_bound (-5/2) hm
  simp only [show (-(-5/2:ℝ)-3/2)=1 by norm_num,Real.rpow_one] at hh
  have hf := (hh.trans (mul_le_mul_right (A.weighted_bound hV hu) _))
  rw [← mul_assoc] at hf
  have he : A.scalarNorm 0 (-5/2) (operator hg V u) ≤
      A.forwardCost A.Λ A.Qg A.Gc (eLpNorm (fun p => A.w p * V p) 2 A.μ) *
        A.scalarNorm 2 (-1/2) u := hf.trans (mul_le_mul_left le_add_self _)
  have ht := he.trans_lt (ENNReal.mul_lt_top
    (A.forwardCost_finite A.Λ A.Qg_finite A.Gc_finite hV.weighted.2) hu.2)
  exact ⟨⟨A.scalar_local _ hm ht,ht⟩,he⟩

end AtlasData
end Curvature.Weighted.Elliptic
