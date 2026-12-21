import Curvature.Graph.Labels.Transfer.Selection

/-!
# Comparing physical volume with working-patch volume

Split a field over the Borel partition, compare the norm in each
chart, then enlarge that chart's integration domain. The constants
use only the common ellipticity cap. The inequalities include inputs
of infinite norm.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels

open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData chart_ae)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)

variable (rank : Index S ↪ ℕ)

theorem split_pieces (f : Y → ℝ) :
    f = ∑ i, (piece S rank i).indicator f := by
  classical
  funext y
  rw [Finset.sum_apply,Finset.sum_eq_single (first S rank y)]
  · exact (indicator_of_mem (show y ∈ piece S rank (first S rank y) from rfl) _).symm
  · intro j _ hj
    exact indicator_of_notMem (show y ∉ piece S rank j from fun he => hj he.symm) _
  · simp

theorem piece_left {i : Index S} {x : X} (hx : x ∈ label S i '' piece S rank i) :
    (label S i).symm x ∈ piece S rank i ∧ x ∈ working S i := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hh := piece_sub S rank i hy
  exact ⟨by rwa [(label S i).left_inv hh.1],hh.2⟩

section
variable [MeasurableSpace Y] [BorelSpace Y]

theorem partition_size {μ : Measure Y} {f : Y → ℝ} (hf : AEStronglyMeasurable f μ)
    {s : ℝ≥0∞} (hs : 1 ≤ s) :
    eLpNorm f s μ ≤ ∑ i, eLpNorm f s (μ.restrict (piece S rank i)) := by
  calc
    _ = eLpNorm (∑ i, (piece S rank i).indicator f) s μ :=
      congrArg (fun z => eLpNorm z s μ) (split_pieces S rank f)
    _ ≤ _ := (eLpNorm_sum_le (fun i _ => hf.indicator (piece_measurable S rank i)) hs).trans_eq
      (Finset.sum_congr rfl fun i _ =>
        eLpNorm_indicator_eq_eLpNorm_restrict (piece_measurable S rank i))

end

def density (Λ : ℝ) (s : ℝ≥0∞) := ENNReal.ofReal (Λ ^ (3 / (2 * s.toReal)))

variable [IsManifold I ∞ Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {g : BilinearField I Y} (hg : IsRiemannian I g)

variable {Λ K : ℝ} (hc : E.Controlled g Λ)

include hc in
theorem physical_bound {s : ℝ≥0∞} (hs : 1 ≤ s) {f : Y → ℝ}
    (hf : AEStronglyMeasurable f (volumeMeasure hg)) (q : Index S → X → ℝ)
    (he : ∀ i, ∀ x ∈ label S i '' piece S rank i,
      ‖f ((label S i).symm x)‖ ≤ K * ‖q i x‖) :
    eLpNorm f s (volumeMeasure hg) ≤ density Λ s * ENNReal.ofReal K *
      ∑ i, eLpNorm (q i) s (patch S i).μ := by
  apply (partition_size S rank hf hs).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (comparison S hc i).mono ((piece_sub S rank i).trans inter_subset_left)
  refine (h.scalar hg (label_atlas S i) (piece_measurable S rank i).nullMeasurableSet f s).1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  have hx := ae_restrict_mem₀ ((Coarea.completed_image_iff
    (EuclideanSpace.basisFun (Fin 3) ℝ) hg (label_atlas S i) h.source).mp
    (piece_measurable S rank i).nullMeasurableSet)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := f ∘ (label S i).symm) (g := q i) (hx.mono fun x h' => he i x h') s).trans ?_
  exact mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono_set _
    (fun _ hx' => (piece_left S rank hx').2))) _

end Curvature.Graph.Labels
