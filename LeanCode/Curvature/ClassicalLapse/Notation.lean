import Curvature.ClassicalLapse.Notation.Sizes
import Curvature.ClassicalLapse.Family.Spaces
import Curvature.Hilbert.EndCutoffs
import Curvature.Geometry.OpenVolume
import Curvature.Harmonic.TensorNorm
import Curvature.Measure.Mollifier
import Curvature.Analysis.TimeDerivative

/-!
# Notation for normal-flow families

Definition 136.2 (`st:classical-lapse:notation`). The time derivatives
are taken within the nondegenerate interval. The completed and Borel
volumes give identical sizes for the smooth fields. At exponent infinity
the norm equals the actual supremum over all points.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

section Volume

local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s : ℕ} {T : Tensor.Field X M r s}

def tensorSize (hg : IsRiemannian I g) (p : ℝ≥0∞) (T : Tensor.Field X M r s) :=
  hg.tensorLp b₀ p univ T

theorem tensor_size (hT : Tensor.RegularOn Initial.basis ∞ T univ) (p : ℝ≥0∞) :
    tensorSize hg p T = eLpNorm (fun x => hg.tensorNorm (T x)) p (volumeMeasure hg) := by
  rw [tensorSize,IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ]
  exact eLpNorm_completion_eq (μ := volumeMeasure hg)
    (continuousOn_univ.mp (hg.tensorNorm_regularOn hT)).aestronglyMeasurable p

theorem tensor_infty (hT : Tensor.RegularOn Initial.basis ∞ T univ) :
    eLpNorm (fun x => hg.tensorNorm (T x)) ⊤ (volumeMeasure hg) =
      ⨆ x, ENNReal.ofReal (hg.tensorNorm (T x)) := by
  have hc := continuousOn_univ.mp (hg.tensorNorm_regularOn hT)
  have he (x : M) : ‖hg.tensorNorm (T x)‖ₑ = ENNReal.ofReal (hg.tensorNorm (T x)) :=
    Real.enorm_of_nonneg (Real.sqrt_nonneg _)
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  simp only [he]
  exact (hg.continuous_length_sup b₀ dense_univ hc).2.symm

theorem tensor_size_top (hT : Tensor.RegularOn Initial.basis ∞ T univ) :
    tensorSize hg ⊤ T = ⨆ x, ENNReal.ofReal (hg.tensorNorm (T x)) :=
  (tensor_size hg hT _).trans (tensor_infty hg hT)

end Volume

/-- Successive norm derivatives, with the appropriate one-sided
limits at both time faces. -/
theorem time_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (hab : a < b) (r : ℕ∞) (f : ℝ → E) :
    ContDiffOn ℝ r f (Icc a b) ↔ ∃ u, Time.IsJet (Icc a b) r f u :=
  Time.contDiffOn_iff_jet (uniqueDiffOn_Icc hab)

/-- Every spatial partial exists, and all its successive time
derivatives are jointly continuous on the closed slab. -/
def Smooth (J : Set ℝ) (U : Set X) (f : ℝ → X → ℝ) : Prop :=
  (∀ t ∈ J, ContDiffOn ℝ ∞ (f t) U) ∧ ∀ β : Index,
    ∃ d : ℕ → ℝ → X → ℝ,
      (∀ y ∈ U, Time.IsJet J ⊤ (fun t => classicalPartial β (f t) y)
        (fun j t => d j t y)) ∧
      ∀ j, ContinuousOn (fun z : ℝ × X => d j z.1 z.2) (J ×ˢ U)

namespace Atlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ} (A : Atlas M N)

def smoothScalar (J : Set ℝ) (f : ℝ → M → ℝ) : Prop :=
  ∀ i, Smooth J (A.chart i).target (fun t => A.scalar (f t) i)

def smoothTensor {r s : ℕ} (J : Set ℝ) (T : ℝ → Tensor.Field X M r s) : Prop :=
  ∀ i ij, Smooth J (A.chart i).target (fun t y => A.components (T t) i y ij)

open Classical in
/-- This is the single-end convention, for every admissible choice
of profile. Its relation to the uniform estimates is definitional. -/
theorem cutoff_eq (χ : ℝ → ℝ) (R : ℝ) (x : M) :
    A.cutoff χ R x = if _h : x ∈ (A.chart 0).source then χ (‖A.chart 0 x‖ / R) else 1 := by
  classical
  by_cases hx : x ∈ (A.chart 0).source
  · have hm : ∃ i, x ∈ (A.endChart i).source := ⟨0,hx⟩
    rw [cutoff,Hilbert.endFunction,dif_pos hm,dif_pos hx]
    rfl
  · have hm : ¬∃ i, x ∈ (A.endChart i).source := fun h => hx h.choose_spec
    rw [cutoff,Hilbert.endFunction,dif_neg hm,dif_neg hx]

end Atlas

theorem exists_profile : ∃ χ : ℝ → ℝ, Hilbert.EndProfile χ ∧ Antitone χ :=
  ⟨_,Hilbert.EndProfile.standard_profile,Hilbert.EndProfile.standard_antitone⟩

end Curvature.ClassicalLapse
