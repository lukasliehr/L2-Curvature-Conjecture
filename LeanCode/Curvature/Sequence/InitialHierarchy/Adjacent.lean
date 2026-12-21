import Curvature.Sequence.InitialHierarchy.Pointwise
import Curvature.Sequence.InitialHierarchy.Integral
import Curvature.Sequence.DistanceCutoffs
import Curvature.Measure.Divergence
import Curvature.DivCurl.Recovery.Commute.Ricci

/-!
# Adjacent norms for any smooth covariant tensor

Lemma `st:remainder-flux:initial-hierarchy`. Apply global integration
by parts to the current and the compact scalar cutoff itself. The
directional bound on that cutoff tends to zero on every complete
component, without requiring the manifold to be connected.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Sequence.InitialHierarchy

open Harmonic (X volumeMeasure)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame frame_nonempty sum_tuples_succ)
open DivCurl.Recovery.Current (traces_add traces_ortho regular_traces covAlong_traces)

local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {g : BilinearField S M} (hg : IsRiemannian S g) {p : M} {d : ℕ}
    {F : Field X M 0 d}

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
local notation "dF" => covariantDerivative b₀ hg.toSmoothMetric F
local notation "ddF" => covariantDerivative b₀ hg.toSmoothMetric dF

theorem adjacent (hc : hg.LengthComplete) (hF : RegularOn b₀ ∞ F univ)
    (h₀ : hg.tensorL2 F < ⊤) (h₁ : hg.tensorL2 dF < ⊤) (h₂ : hg.tensorL2 ddF < ⊤) :
    (hg.tensorL2 dF).toReal ^ 2 ≤ √3 * (hg.tensorL2 F).toReal * (hg.tensorL2 ddF).toReal := by
  let μ := volumeMeasure hg
  let f := fun p => hg.tensorNorm (F p)
  let u := fun p => hg.tensorNorm (dF p)
  let w := fun p => hg.tensorNorm (ddF p)
  have hG := smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hF
  have hH := smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hG
  have hf : MemLp f 2 μ :=
    ⟨(hg.continuous_tensorNorm_regular hF.coarea).aestronglyMeasurable,h₀⟩
  have hu : MemLp u 2 μ :=
    ⟨(hg.continuous_tensorNorm_regular hG.coarea).aestronglyMeasurable,h₁⟩
  have hw : MemLp w 2 μ :=
    ⟨(hg.continuous_tensorNorm_regular hH.coarea).aestronglyMeasurable,h₂⟩
  obtain ⟨χ,hχ,ht⟩ := integer_cutoffs hg hc
  let Z := current hg F
  have hz : ContMDiff S (S).tangent 1 (T% Z) :=
    (contMDiffOn_univ.mp (current_smooth hg hF)).of_le (by simp)
  have hfn (p) : 0 ≤ f p := Real.sqrt_nonneg _
  have hun (p) : 0 ≤ u p := Real.sqrt_nonneg _
  have hwn (p) : 0 ≤ w p := Real.sqrt_nonneg _
  refine exhaustion hf hu hw χ (fun n p => χ n p * hg.divergence Z p)
    (fun n p => mvfderiv S (χ n) p (Z p)) (fun n => (hχ n).1.continuous.aestronglyMeasurable)
    (fun n => (hχ n).2.2.1) ht ?_ ?_ ?_
  · intro n
    exact hg.global_parts (EuclideanSpace.basisFun (Fin 3) ℝ) hz ((hχ n).1.of_le (by simp))
      ((hχ n).2.1.inter_right isClosed_closure)
  · intro n p
    have hp := (hχ n).2.2.1 p
    have ha : u p ^ 2 ≤ hg.divergence Z p + √3 * (f p * w p) :=
      divergence_bound hg hF p
    rw [Real.norm_of_nonneg (hfn p),Real.norm_of_nonneg (hwn p)]
    refine (mul_le_mul_of_nonneg_left ha hp.1).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hfn p) (hwn p))) hp.2)
  · intro n p
    rw [Real.norm_of_nonneg (hfn p),Real.norm_of_nonneg (hun p)]
    exact (neg_le_abs _).trans (((hχ n).2.2.2.1 p (Z p)).trans
      (mul_le_mul_of_nonneg_left (current_bound hg F p) (by positivity)))

end Curvature.Sequence.InitialHierarchy
