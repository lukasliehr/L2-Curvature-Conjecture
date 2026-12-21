import Curvature.Sequence.ControlledCover
import Curvature.Sequence.GlobalSobolev.Overlap

/-!
# Global estimates on a controlled cover

Part 19, `st:initial-all:global-sobolev`. Both sides of the three
estimates use the completed Riemannian volume and extended values.
The estimates apply in particular when only the indicated right
side is finite. No connectedness, nonempty family, or positive rank
assumption is needed.
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Sequence.ControlledCover

open Harmonic (X)

universe u v w k

local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {r S N : ℝ} {ι : Type k} {p : ι → M}
    (h : ControlledCover.{u,v,w,k} hg r S N p)
    {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {V : M → Type w} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    [ContMDiffVectorBundle ∞ B V I] [IsContMDiffRiemannianBundle I ∞ B V]
    {D : CovariantDerivative I B V} {Z : ∀ x, V x}
    (hd : Current.SmoothConnection D) (hm : D.IsMetricCompatible)
    (hZ : ContMDiff I ((I).prod 𝓘(ℝ,B)) 1 (T% Z))

include h hd hm hZ

theorem global_six :
    let F := fun x => ‖Z x‖
    let dF := Green.derivativeLength hg D Z
    let C := ENNReal.ofReal S * ENNReal.ofReal (Real.sqrt N)
    hg.scalarLp b₀ 6 univ F ≤ C *
      (hg.scalarLp b₀ 2 univ dF + ENNReal.ofReal r⁻¹ * hg.scalarLp b₀ 2 univ F) ∧
    hg.scalarLp b₀ 6 univ F ≤ C *
      (hg.scalarLp b₀ 2 univ dF + ENNReal.ofReal (r ^ (-(1/4:ℝ))) * hg.scalarLp b₀ 4 univ F) := by
  intro F dF C
  haveI := h.countable
  have hF : Measurable (α := hg.spatialSpace b₀) F :=
    fun _ hs => hg.spatialVolume_borel b₀ ((COne.section_length_continuous hZ).measurable hs)
  have hG : Measurable (α := hg.spatialSpace b₀) dF :=
    fun _ hs => hg.spatialVolume_borel b₀ ((COne.length_continuous hZ hg hd).measurable hs)
  simp only [IsRiemannian.scalarLp_univ]
  exact GlobalSobolev.combine_bounds
    (Y := hg.spatialSpace b₀) (μ := hg.spatialVolume b₀)
    (U := fun i => hg.spatialBall (p i) r) (V := fun i => hg.spatialBall (p i) (4*r))
    (S := S) (fun _ => hg.spatialBall_completed _ _ _)
    (fun _ => hg.spatialBall_completed _ _ _) h.cover h.multiplicity h.scale.1
    h.overlap_finset h.volume hF hG (fun i => h.c3 i hd hm hZ)

theorem global_pointwise (x : M) :
    ‖Z x‖ₑ ≤ ENNReal.ofReal S * (
      ENNReal.ofReal (r ^ (-(1/2:ℝ))) * hg.scalarLp b₀ 6 univ (fun y => ‖Z y‖) +
      ENNReal.ofReal (r ^ (1/2:ℝ)) * hg.scalarLp b₀ 6 univ (Green.derivativeLength hg D Z)) := by
  obtain ⟨i,hi⟩ := h.cover x
  have hlo (u : M → ℝ) :
      hg.scalarLp b₀ 6 (hg.spatialBall (p i) (4*r)) u ≤ hg.scalarLp b₀ 6 univ u := by
    rw [hg.scalarLp_univ]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  exact (h.c4 i hd hm hZ hi).trans (mul_le_mul_right (add_le_add
    (mul_le_mul_right (hlo _) _) (mul_le_mul_right (hlo _) _)) _)

theorem global_sup :
    let A := ENNReal.ofReal S * (
      ENNReal.ofReal (r ^ (-(1/2:ℝ))) * hg.scalarLp b₀ 6 univ (fun y => ‖Z y‖) +
      ENNReal.ofReal (r ^ (1/2:ℝ)) * hg.scalarLp b₀ 6 univ (Green.derivativeLength hg D Z))
    (⨆ x, ‖Z x‖ₑ) ≤ A ∧ hg.scalarLp b₀ ⊤ univ (fun x => ‖Z x‖) ≤ A := by
  intro A
  refine ⟨iSup_le (h.global_pointwise hd hm hZ),?_⟩
  rw [hg.scalarLp_univ,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  refine essSup_le_of_ae_le A ?_
  exact .of_forall fun x => by
    change ‖‖Z x‖‖ₑ ≤ A
    rw [← ofReal_norm,norm_norm,ofReal_norm]
    exact h.global_pointwise hd hm hZ x

end Curvature.Sequence.ControlledCover
