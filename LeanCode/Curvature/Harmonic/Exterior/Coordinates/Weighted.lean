import Curvature.Weighted.Anchored
import Curvature.Weighted.SmallFill.Fill
import Curvature.Weighted.TensorTransfer
import Curvature.Weighted.WeakCalculus.Infinity
import Curvature.Introduction.End.Chart

/-!
# Weighted input to the change of exterior coordinates

For `st:a3-harmonic-end:coordinates` the initial arrays have the
Euclidean norm on nine entries. Pass to the same entries in the
Frobenius norm. Apply the whole-space estimates only to smooth
extensions and to the derivative of the anchored correction.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorCoordinates

open Weighted
open RicciCoordinates (Mat)
open Extension.Ball.Density (D₁ D₂ D₁_continuous D₂_continuous)
open ExteriorCutoff (local_all first_weak cut)

local instance : InnerProductSpace ℝ (Mat 3) := InteriorHessian.frobeniusInner 3

private theorem matrix_mem {a : X → EndChart.Array} {p : X → Mat 3} {s : ℕ} {δ : ℝ}
    (he : ∀ x i j, p x i j = a x (i,j)) (hm : MemWeighted (exterior 1) s δ a) :
    MemWeighted (exterior 1) s δ p := by
  rw [memWeighted_iff_coordinates Anchored.matrixBasis]
  rw [memWeighted_iff_coordinates (EuclideanSpace.basisFun (Fin 3 × Fin 3) ℝ)] at hm
  simp only [Anchored.matrix_entry,he]
  simpa only [coordinate_apply,EuclideanSpace.basisFun_repr] using! hm

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

theorem metric_mem (c : EndChart M) (g : BilinearField I M)
    (hm : MemWeighted (exterior 1) 2 (-1/2) (c.metricArray g)) :
    MemWeighted (exterior 1) 2 (-1/2) (metricMatrix c.chart g - 1) := by
  refine matrix_mem (fun x i j => ?_) hm
  rw [Pi.sub_apply,Pi.one_apply,Matrix.sub_apply,Matrix.one_apply,c.metricArray_apply]
  rfl

theorem second_mem (c : EndChart M) (k : BilinearField I M)
    (hm : MemWeighted (exterior 1) 1 (-3/2) (c.array k)) :
    MemWeighted (exterior 1) 1 (-3/2) (metricMatrix c.chart k) := by
  refine matrix_mem (fun x i j => ?_) hm
  rw [c.array_apply]
  rfl

variable {f : X → Mat 3}

/-- Convert the weak ordered bounds to bounds on the classical arrays. -/
theorem first_bounds (hf : ContDiff ℝ ∞ f) (hm : Anchored.MemA f) :
    MemLp (D₁ f) 3 ∧ MemLp (weight • D₁ f) 6 := by
  obtain ⟨_,_,_,_,_,_,h₃,h₆⟩ := hm.metric_gradients
  have he := (local_all (Ω := ⊤) hf.contDiffOn 1).gradient_unique (first_weak hf.contDiffOn)
  rw [vol_top] at he
  constructor
  · refine h₃.of_le (D₁_continuous hf).aestronglyMeasurable ?_
    filter_upwards [he] with x hx
    rw [← gradient_eq_ordered,hx]
  · refine h₆.of_le (weight_smooth.continuous.smul (D₁_continuous hf)).aestronglyMeasurable ?_
    filter_upwards [he] with x hx
    rw [Pi.smul_apply',norm_smul,norm_smul,← gradient_eq_ordered,hx]

theorem second_bounds (hf : ContDiff ℝ ∞ f) (hm : Anchored.MemA f) :
    MemLp (fun x => (weight x)⁻¹ • f x) 2 ∧ MemLp (D₁ f) 2 ∧ MemLp (weight • D₂ f) 2 := by
  have h := (TensorWeights.metric_raw hf.contDiffOn).mp hm
  rw [vol_top] at h
  exact ⟨⟨((weight_smooth.continuous.inv₀ fun x => (weight_pos x).ne').smul
    hf.continuous).aestronglyMeasurable,h.1⟩,⟨(D₁_continuous hf).aestronglyMeasurable,h.2.1⟩,
    ⟨(weight_smooth.continuous.smul (D₂_continuous hf)).aestronglyMeasurable,h.2.2⟩⟩

theorem second_form_three (hm : MemWeighted ⊤ 1 (-3/2) f) : MemLp f 3 := by
  have h₂ : MemLp f 2 := by
    simpa only [firstWeight,show (-(-3/2)-1/2:ℝ) = 1 by norm_num,sub_self,powWeight_zero]
      using! hm.zero_mem
  have h₆ : MemLp f 6 := by
    simpa only [firstWeight,show (-(-1/2)-1/2:ℝ) = 0 by norm_num,powWeight_zero]
      using! (hm.mono_weight (by norm_num : (-3/2:ℝ) ≤ -1/2)).six.1
  exact ⟨h₂.1,(three_between h₂.1).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₂.2.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₆.2.ne))⟩

theorem second_fill {L : ℝ} (hL : 1 < L) (hf : ContDiffOn ℝ ∞ f (exterior 1))
    (hm : MemWeighted (exterior 1) 1 (-3/2) f) :
    ContDiff ℝ ∞ (cut L f) ∧ EqOn (cut L f) f (exterior (2*L)) ∧
      MemWeighted ⊤ 1 (-3/2) (cut L f) ∧ MemLp (cut L f) 3 := by
  obtain ⟨_,_,_,h⟩ := ExteriorCutoff.exterior_cutoff
  have hw := h L hL 1 (Or.inl rfl) _ f hf
  rw [show ((1:ℕ):ℝ)-5/2 = -3/2 by norm_num] at hw
  obtain ⟨hs,_,_,hp⟩ := hw hm
  refine ⟨hs,fun x hx => ?_,hp,second_form_three hp⟩
  rw [cut,Pi.smul_apply',ExteriorCutoff.outer (zero_lt_one.trans hL) (le_of_lt hx),one_smul]

end Curvature.Harmonic.ExteriorCoordinates
