import Curvature.Weighted.Elliptic.Caps
import Curvature.Green.Capacity.Core.Estimates
import Curvature.Weighted.Products.Gradient
import Curvature.Green.Energy

/-!
# Scalar Hardy estimate on a single end

For Lemma 16.9, the free inner trace estimate in the end chart
costs a factor two. The volume and dual norm comparisons together
contribute exactly Λ². Nothing is imposed on the inner sphere.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Green (endCore endTail endTail_open)
open Green.Capacity (gradientSize gradientSize_eq norm_two_sq)
open Harmonic (volumeMeasure)
open Hilbert.ManifoldEnergy (SobolevBound Space tests)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]

def CoreAtlas.divWeight (A : CoreAtlas M) (u : M → ℝ) (p : M) := u p / A.w p

theorem CoreAtlas.divWeight_le (A : CoreAtlas M) (u : M → ℝ) (p : M) :
    ‖A.divWeight u p‖ ≤ ‖u p‖ := by
  rw [divWeight,norm_div,Real.norm_of_nonneg (zero_le_one.trans (A.w_one p))]
  exact div_le_self (norm_nonneg _) (A.w_one _)

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (u : tests M)

theorem free_trace (i : Fin A.ne) :
    let U := A.aeEnds.read u i
    eLpNorm (fun x => U x / ‖x‖) 2 (volume.restrict (exterior (2*A.R₀))) ≤
      ENNReal.ofReal (2 * (A.Λ^(5/4:ℝ) * gradientSize hg u)) := by
  intro U
  let a := 2*A.R₀
  let O := exterior a
  let μ : Measure X := volume.restrict (O : Set X)
  have ha : A.R₀ < a := by unfold a; linarith [A.radius]
  have hΛ := zero_lt_one.trans_le A.one
  have hs : 0 ≤ gradientSize hg u := ENNReal.toReal_nonneg
  have ht : (O : Set X) ⊆ (A.ends i).target := fun _ hx => (A.end_mem i).mpr (ha.trans hx)
  obtain ⟨hv,_,he,_⟩ := A.aeEnds.end_trace i u ha (lt_add_one a)
  have hd := A.aeEnds.exterior_gradient u i ha
  have hm : MemLp (classicalGradient U) 2 μ :=
    ⟨((Green.Capacity.Cube.continuous_gradient (A.ends i).open_target
      (A.aeEnds.chart_smooth i u)).mono ht).aestronglyMeasurable
        O.isOpen.measurableSet,hd.trans_lt ENNReal.ofReal_lt_top⟩
  have hc : ContinuousOn (fun x => U x / ‖x‖) O :=
    ((A.aeEnds.chart_smooth i u).continuousOn.mono ht).div continuous_norm.continuousOn
      fun _ hx => ((A.radius_pos.trans ha).trans hx).ne'
  have hu : MemLp (fun x => U x / ‖x‖) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable O.isOpen.measurableSet)).mpr
    simp only [norm_div,Real.norm_of_nonneg (norm_nonneg _),Real.norm_eq_abs,div_pow]
    exact hv
  rw [← ENNReal.ofReal_toReal hu.2.ne]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_two_sq hu]
  simp only [norm_div,Real.norm_of_nonneg (norm_nonneg _),Real.norm_eq_abs,div_pow]
  rw [show (2:ℝ)^2=4 by norm_num]
  exact he.trans (mul_le_mul_of_nonneg_left ((norm_two_sq hm).symm.trans_le
    (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal (by positivity) hd) _))
      (by norm_num))

theorem hardy_end (i : Fin A.ne) :
    eLpNorm (A.divWeight u.val) 2 (A.μ.restrict (endTail (A.ends i) (2*A.R₀))) ≤
      ENNReal.ofReal (2 * A.Λ^2 * gradientSize hg u) := by
  let a := 2*A.R₀
  let c := A.ends i
  have ha : A.R₀ < a := by unfold a; linarith [A.radius]
  have hΛ := zero_lt_one.trans_le A.one
  have ht : (exterior a : Set X) ⊆ c.target := fun _ hx => (A.end_mem i).mpr (ha.trans hx)
  have he : c '' endTail c a = (exterior a : Set X) := by
    rw [show endTail c a = c.symm '' (exterior a : Set X) from A.aeEnds.tail_image i ha.le]
    exact c.image_symm_image_of_subset_target ht
  have hh := ((A.end_comparison i).mono (show endTail c a ⊆ c.source from inter_subset_left)).scalar
    hg (A.end_atlas i) (endTail_open _ _).measurableSet.nullMeasurableSet (A.divWeight u.val) 2
  have hb := hh.1
  erw [he,show 3/(2*(2:ℝ≥0∞).toReal)=3/4 by norm_num] at hb
  have hl : eLpNorm (A.divWeight u.val ∘ c.symm) 2 (volume.restrict (exterior a)) ≤
      eLpNorm (fun x => A.aeEnds.read u i x / ‖x‖) 2 (volume.restrict (exterior a)) := by
    apply eLpNorm_mono_ae
    filter_upwards [ae_restrict_mem (exterior a).isOpen.measurableSet] with x hx
    have hx' : a < ‖x‖ := hx
    change ‖u.val (c.symm x) / A.w ((A.ends i).symm x)‖ ≤ ‖u.val (c.symm x) / ‖x‖‖
    rw [A.w_end i x hx'.le,norm_div,norm_div,Real.norm_of_nonneg (weight_pos _).le,
      Real.norm_of_nonneg (norm_nonneg _)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ((A.radius_pos.trans ha).trans hx')
      (norm_le_weight _)
  refine (hb.trans (mul_le_mul_right (hl.trans (A.free_trace u i)) _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hr : A.Λ^(3/4:ℝ) * A.Λ^(5/4:ℝ) = A.Λ^2 := by
    rw [← Real.rpow_add hΛ,show (3:ℝ)/4+5/4=2 by norm_num,Real.rpow_two]
  rw [← hr]
  ring

end AtlasData
end Curvature.Weighted.Elliptic
