import Curvature.Geometry.Distance.Basic
import Curvature.Geometry.MetricDefinitions.SpatialMeasure

/-!
# Spatial balls and norms for the completed Riemannian volume

Definition 121.1 (`st:fm183-1:spatial-norms`). The statements apply
in every finite dimension, in particular on the three-manifolds of
Section 121. A ball is entirely within one component, as the intrinsic
extended distance between different components is infinite.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)

/-- An open metric ball, with the length distance of the given metric. -/
def spatialBall (x : M) (ρ : ℝ) : Set M := {y | hg.edist x y < ENNReal.ofReal ρ}

section Ball
variable [T2Space M]

theorem spatialBall_subset_component (x : M) (ρ : ℝ) :
    hg.spatialBall x ρ ⊆ connectedComponent x :=
  fun y hy => (hg.edist_lt_top_iff x y).mp (lt_of_lt_of_le hy le_top)

theorem isOpen_spatialBall (x : M) (ρ : ℝ) : IsOpen (hg.spatialBall x ρ) :=
  hg.isOpen_edist_lt x _

theorem measurableSet_spatialBall [MeasurableSpace M] [BorelSpace M] (x : M) (ρ : ℝ) :
    MeasurableSet (hg.spatialBall x ρ) := (hg.isOpen_spatialBall x ρ).measurableSet

theorem spatialBall_connected [PreconnectedSpace M] (x : M) (ρ : ℝ) :
    hg.spatialBall x ρ = {y | hg.dist x y < ρ} := by
  ext y
  exact ENNReal.lt_ofReal_iff_toReal_lt (hg.finite_edist x y)

end Ball

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

/-- Restrict the completion to the selected set. -/
def spatialRestriction (A : Set M) : Measure (hg.spatialSpace b) :=
  (hg.spatialVolume b).restrict A

theorem spatialRestriction_apply (A : Set M) {B : Set (hg.spatialSpace b)}
    (hB : MeasurableSet B) : hg.spatialRestriction b A B = hg.spatialVolume b (B ∩ A) :=
  Measure.restrict_apply hB

theorem spatialBall_completed [T2Space M] (x : M) (ρ : ℝ) :
    MeasurableSet (α := hg.spatialSpace b) (hg.spatialBall x ρ) :=
  hg.spatialVolume_borel b (hg.measurableSet_spatialBall x ρ)

/-- An extended scalar norm. Functions defined only on a measurable
set can be passed via `Spatial.zeroExtend`. -/
def scalarLp (p : ℝ≥0∞) (A : Set M) (f : M → ℝ) : ℝ≥0∞ :=
  Spatial.extendedNorm (hg.spatialVolume b) p A f

/-- All fibres are measured using the metric at the actual base point. -/
def tensorLp {r s : ℕ} (p : ℝ≥0∞) (A : Set M)
    (F : ∀ x : M, Tensor (TangentSpace 𝓘(ℝ, E) x) r s) : ℝ≥0∞ :=
  hg.scalarLp b p A (fun x => hg.tensorNorm (F x))

theorem scalarLp_univ (p : ℝ≥0∞) (f : M → ℝ) :
    hg.scalarLp b p univ f = eLpNorm f p (hg.spatialVolume b) :=
  Spatial.extendedNorm_univ _ _ _

theorem scalarLp_null (p : ℝ≥0∞) (A : Set M) (hA : hg.spatialVolume b A = 0) (f : M → ℝ) :
    hg.scalarLp b p A f = 0 := Spatial.extendedNorm_null hA

theorem tensorLp_zero_exception {r s : ℕ} (p : ℝ≥0∞) (A N : Set M)
    (hN : hg.spatialVolume b N = 0)
    (F : ∀ x : M, Tensor (TangentSpace 𝓘(ℝ, E) x) r s) :
    hg.scalarLp b p A (Nᶜ.indicator (fun x => hg.tensorNorm (F x))) = hg.tensorLp b p A F :=
  Spatial.extendedNorm_zero_exception hN

theorem finite_scalarLp_class (p : ℝ≥0∞) (A : Set M)
    (f : hg.spatialSpace b → ℝ) (hf : Measurable f) (hfin : hg.scalarLp b p A f < ⊤) :
    ∃ U : Lp ℝ p (hg.spatialRestriction b A), U =ᵐ[hg.spatialRestriction b A] f ∧
      ‖U‖ = (hg.scalarLp b p A f).toReal := by
  have hm : MemLp f p (hg.spatialRestriction b A) := ⟨hf.aestronglyMeasurable, hfin⟩
  exact ⟨hm.toLp _, hm.coeFn_toLp, Lp.norm_toLp _ hm⟩

end Curvature.IsRiemannian
