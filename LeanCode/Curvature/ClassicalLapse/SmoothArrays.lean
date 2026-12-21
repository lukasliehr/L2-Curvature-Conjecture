import Curvature.ClassicalLapse.Family.Atlas
import Curvature.Extension.Classical.Notation
import Curvature.Restart.BallSupremum
import Curvature.WaveAtlas.Restricted.Comparison
import Curvature.WaveAtlas.Spatial.Translation
import Curvature.Analysis.MixedProduct.Open

/-!
# Uniform pointwise bounds on the smaller normal charts

Part 20, `st:fe207-2:smooth-arrays`. Shifting a Cartesian derivative
index is injective. This bounds the Hilbert norm of the differentiated
field by the derivative sum of the original field, with no factor
depending on the target or on the order.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.ClassicalLapse
open Weighted (X Region Index JetIndex degree derivative unweightedNorm vol)
open Sobolev (axis)
open Extension.Classical (classicalPartial Wnorm MemW)
open Restart.BallSupremum (constant pointwise)

def arrayConstant := max 1 (constant (1/2))

theorem one_le_arrayConstant : 1 ≤ arrayConstant := le_max_left _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Region} {f : X → E} {α : Index} {m : ℕ} {y : X}

namespace SmoothArrays

theorem smooth (hf : ContDiffOn ℝ ∞ f D) (α : Index) :
    ContDiffOn ℝ ∞ (classicalPartial α f) D := by
  rw [classicalPartial,← Mixed.derivs_axis]
  exact Mixed.smooth_derivs axis hf D.isOpen α

theorem compose (hf : ContDiffOn ℝ ∞ f D) (α β : Index) :
    EqOn (classicalPartial β (classicalPartial α f)) (classicalPartial (α+β) f) D := by
  simp only [classicalPartial,← Mixed.derivs_axis]
  induction β using Mixed.index_induction with
  | base => simp; exact fun _ _ => rfl
  | step β i ih =>
    intro x hx
    rw [Mixed.derivs_step axis (Mixed.smooth_derivs axis hf D.isOpen α) D.isOpen β i hx,
      ← add_assoc, Mixed.derivs_step axis hf D.isOpen _ i hx,
      (ih.eventuallyEq_of_mem (D.isOpen.mem_nhds hx)).fderiv_eq]

def shift (hα : degree α ≤ m) : JetIndex 2 ↪ JetIndex (m+2) where
  toFun β := ⟨α + β.val,Weighted.mem_indices.mpr (by
    simp only [degree,Pi.add_apply,Finset.sum_add_distrib]
    exact add_le_add hα (Weighted.mem_indices.mp β.property))⟩
  inj' _ _ h := Subtype.ext (add_left_cancel
    (congrArg (fun γ : JetIndex (m+2) => γ.val) h))

variable [FiniteDimensional ℝ E]

theorem partial_le (hf : ContDiffOn ℝ ∞ f D) (hα : degree α ≤ m) :
    unweightedNorm D 2 (classicalPartial α f) ≤ Wnorm D (m+2) 2 f := by
  have he (β : Index) : derivative D β (classicalPartial α f) =ᵐ[vol D]
      derivative D (α+β) f := by
    refine (WaveAtlas.Spatial.derivative_formula (smooth hf α) β).trans
      (EventuallyEq.trans ?_ (WaveAtlas.Spatial.derivative_formula hf (α+β)).symm)
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx using compose hf α β hx
  refine le_trans (b := Wnorm D 2 2 (classicalPartial α f)) ?_ ?_
  · apply Weighted.le_of_sq_eNorm
    rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq,Wnorm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le
  · unfold Wnorm
    refine le_trans ?_ (Finset.sum_le_sum_of_subset
      (Finset.subset_univ (Finset.univ.map (shift hα))))
    rw [Finset.sum_map]
    exact Finset.sum_le_sum fun β _ => (eLpNorm_congr_ae (he β.val)).le

theorem covering (hD : D = Weighted.ball 1 ∨ D = Weighted.exterior 2) (hy : y ∈ D) :
    ∃ c : X, ball c (1/2) ⊆ D ∧ y ∈ ball c (1/2) := by
  rcases hD with rfl|rfl
  · let c := (1/2 : ℝ) • y
    have hc : ‖c‖ < 1/2 := by
      rw [show c = (1/2 : ℝ) • y from rfl,norm_smul,Real.norm_of_nonneg (by norm_num)]
      linarith [show ‖y‖ < 1 from hy]
    refine ⟨c,fun z hz => ?_,?_⟩
    · rw [mem_ball,dist_eq_norm] at hz
      change ‖z‖ < 1
      linarith [norm_sub_norm_le z c]
    · have he : y - c = c := by unfold c; module
      rwa [mem_ball,dist_eq_norm,he]
  · obtain ⟨p,hp⟩ := WaveAtlas.centered (show (0:ℝ) < 1/4 by norm_num)
      (by norm_num : (1:ℝ) ≤ 2) (show 2 < ‖y‖ from hy)
    refine ⟨p.val,fun z hz => ?_,?_⟩
    · rw [mem_ball,dist_eq_norm,norm_sub_rev] at hz
      change 2 < ‖z‖
      linarith [norm_sub_norm_le p.val z,p.property]
    · rw [mem_ball,dist_eq_norm]
      norm_num at hp ⊢
      exact hp

theorem estimate (hD : D = Weighted.ball 1 ∨ D = Weighted.exterior 2)
    (hf : ContDiffOn ℝ ∞ f D) (hm : MemW D (m+2) 2 f) (hα : degree α ≤ m) (hy : y ∈ D) :
    ‖classicalPartial α f y‖ ≤ arrayConstant * (Wnorm D (m+2) 2 f).toReal := by
  have hs := smooth hf α
  have h := partial_le hf hα
  have hg : Weighted.MemSobolev D 2 (classicalPartial α f) :=
    ⟨Weighted.classical_localSobolev (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),
      h.trans_lt hm.2.2⟩
  obtain ⟨c,hc,hy'⟩ := covering hD hy
  exact (pointwise (by norm_num) hg hs.continuousOn hc hy').trans
    (mul_le_mul (le_max_right _ _) (ENNReal.toReal_mono hm.2.2.ne h)
      ENNReal.toReal_nonneg (zero_le_one.trans one_le_arrayConstant))

end SmoothArrays

theorem smooth_arrays {N : ℕ} (i : Fin (N+1)) [FiniteDimensional ℝ E]
    (hf : ContDiffOn ℝ ∞ f (Ω i)) (hm : MemW (Ω i) (m+2) 2 f)
    (hα : degree α ≤ m) (hy : y ∈ Ω i) :
    ‖classicalPartial α f y‖ ≤ arrayConstant * (Wnorm (Ω i) (m+2) 2 f).toReal := by
  refine SmoothArrays.estimate ?_ hf hm hα hy
  cases i using Fin.cases <;> simp

end Curvature.ClassicalLapse
