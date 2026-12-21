import Curvature.Graph.Intrinsic.Geometry.Control
import Curvature.Green.Comparison.Norm
import Curvature.Graph.Labels.Transfer.Selection

/-!
# Integrating the label bounds

For `st:a15-induced:persistence`, assign each point to the first
working chart which covers it, including the end chart. The
density comparison is taken in these spatial labels in both
applications, including the ambient curvature array.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X volumeMeasure)
open Labels (Index label available patch working)
open WaveAtlas (Layout Selection CollarParameters)
local notation "S" => 𝓘(ℝ,X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (W : Selection p E)
    {g : BilinearField S Y} (hg : IsRiemannian S g) {K A : ℝ} {M : ℝ≥0∞}
    {B : Type*} [NormedAddCommGroup B]

def transferCost (K A : ℝ) (M : ℝ≥0∞) :=
  ∑ _ : Index W, ENNReal.ofReal (K ^ (3 / (2 * (2:ℝ≥0∞).toReal))) *
    (ENNReal.ofReal (Real.sqrt A) * M)

omit [IsManifold S ∞ Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem transferCost_finite (K A : ℝ) (hM : M < ⊤) : transferCost W K A M < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM)

theorem transfer (hK : 1 ≤ K) (hG : Geometry.Control W g K)
    (u : Y → ℝ) (hu : Continuous u) (v : Index W → X → B)
    (hb : ∀ i, ∀ y ∈ available W i, u y ^ 2 ≤ A * ‖v i (label W i y)‖^2)
    (hm : ∀ i, eLpNorm (v i) 2 (patch W i).μ ≤ M) :
    eLpNorm u 2 (volumeMeasure hg) ≤ transferCost W K A M := by
  let r := Labels.enumeration W
  let t (i : Index W) := Labels.piece W r i
  let L (i : Index W) := (t i).indicator u
  have he : u = ∑ i, L i := by
    funext y
    rw [Finset.sum_apply,Finset.sum_eq_single (Labels.first W r y)]
    · exact (indicator_of_mem (show y ∈ t (Labels.first W r y) from rfl) u).symm
    · exact fun i _ hi => indicator_of_notMem
        (show y ∉ t i from fun hy => hi (Eq.symm hy)) _
    · simp
  have ha (i : Index W) : MeasurableSet (t i) := Labels.piece_measurable W r i
  have hL (i) (_ : i ∈ Finset.univ) : AEStronglyMeasurable (L i) (volumeMeasure hg) :=
    (hu.measurable.indicator (ha i)).aestronglyMeasurable
  rw [he]
  refine (eLpNorm_sum_le hL (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum ?_)
  intro i _
  let c := label W i
  have h₀ : t i ⊆ available W i := Labels.piece_sub W r i
  have hs : c '' t i ⊆ (working W i : Set X) := by
    rintro _ ⟨y,hy,rfl⟩
    exact (h₀ hy).2
  have hc : Green.Comparison g c (t i) K :=
    ⟨h₀.trans inter_subset_left,hK,fun _ hx => hG i _ (Labels.working_sub W i (hs hx))⟩
  unfold L
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (ha i)]
  refine (hc.scalar hg (Labels.label_atlas W i) (ha i).nullMeasurableSet u 2).1.trans
    (mul_le_mul_right ?_ _)
  have he' : ∀ᵐ x ∂volume.restrict (c '' t i), ‖(u ∘ c.symm) x‖ ≤ Real.sqrt A * ‖v i x‖ := by
    filter_upwards [ae_restrict_mem₀ ((Coarea.completed_image_iff
      (EuclideanSpace.basisFun (Fin 3) ℝ) hg (Labels.label_atlas W i) hc.source).mp
      (ha i).nullMeasurableSet)] with x hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [Function.comp_apply,c.left_inv (hc.source hy),Real.norm_eq_abs]
    exact (Real.sqrt_sq_eq_abs _).symm.le.trans ((Real.sqrt_le_sqrt (hb i y (h₀ hy))).trans_eq
      (by rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]))
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he' 2).trans
    (mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)).trans (hm i)) _)

end Curvature.Graph.Intrinsic
