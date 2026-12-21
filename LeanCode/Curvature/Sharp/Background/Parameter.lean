import Curvature.Measure.ParameterDerivatives
import Curvature.Calculus.CoordinateProducts.Leibniz

/-!
# Differentiating a compact parameter integral

For (B16) of Remark 23.3 each bound on a partial is local in
the spatial variable. No global bound in the open set and no
countability assumption on the compact parameter are required.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain MultiIndex axis directional coordinateDirections)
open Mixed (derivs unitIndex)
variable {Y B : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {d k m : ℕ} {U : Set (Domain d)} {f : Domain d → Y → B}

def jet (f : Domain d → Y → B) (α : MultiIndex d) (x : Domain d) (y : Y) :=
  derivs axis α (fun z => f z y) x

omit [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [FiniteDimensional ℝ B] in
@[simp] theorem jet_zero (f : Domain d → Y → B) : jet f 0 = f := by
  funext x y
  rw [jet,Mixed.derivs_zero]

variable (ν) (ho : IsOpen U) (hf : ∀ y, ContDiffOn ℝ m (fun x => f x y) U)
    (hj : ∀ α : MultiIndex d, (∑ i, α i) ≤ m →
      ContinuousOn (Function.uncurry (jet f α)) (U ×ˢ univ))
include ho hf hj

private theorem local_parameter {V : Set (Domain d)} (hv : IsOpen V)
    {K : Set (Domain d)} (hk : IsCompact K) (hV : V ⊆ K) (hK : K ⊆ U) :
    ContDiffOn ℝ m (fun x => ∫ y, f x y ∂ν) V ∧
    ∀ α : MultiIndex d, (∑ i, α i) ≤ m →
      EqOn (derivs axis α (fun x => ∫ y, f x y ∂ν)) (fun x => ∫ y, jet f α x y ∂ν) V := by
  letI := FiniteDimensional.complete ℝ B
  have hh (α : MultiIndex d) : ∃ C : ℝ, (∑ i, α i) ≤ m →
      ∀ x ∈ V, ∀ y, ‖jet f α x y‖ ≤ C := by
    by_cases h : (∑ i, α i) ≤ m
    · obtain ⟨C,hC⟩ := (hk.prod (isCompact_univ (X := Y))).exists_bound_of_continuousOn
        ((hj α h).mono (prod_mono hK Subset.rfl))
      exact ⟨C,fun _ x hx y => hC (x,y) ⟨hV hx,trivial⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose C hC using hh
  have hsub := hV.trans hK
  have hc (α : MultiIndex d) (hα : (∑ i, α i) ≤ m) (y : Y) : ContinuousOn (fun x => jet f α x y) V :=
    (hj α hα).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hsub hx,trivial⟩)
  have hm (α : MultiIndex d) (hα : (∑ i, α i) ≤ m) (x) (hx : x ∈ V) : StronglyMeasurable (jet f α x) := by
    have hu : Continuous (jet f α x) :=
      (hj α hα).comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hsub hx,trivial⟩)
    exact hu.stronglyMeasurable
  have hd (α : MultiIndex d) (hα : (∑ i, α i) < m) (y : Y) :
      ContDiffOn ℝ 1 (fun x => jet f α x y) V :=
    (CoordinateProducts.regular ho (hf y) (k := 1) (α := α) (by omega)).mono hsub
  have he (α : MultiIndex d) (hα : (∑ i, α i) < m) (i : Fin d) (x)
      (hx : x ∈ V) (y : Y) : fderiv ℝ (fun z => jet f α z y) x (axis i) =
        jet f (α+unitIndex i) x y :=
    (CoordinateProducts.step ho (hf y) (α := α) hα i (hsub hx)).symm
  obtain ⟨_,hs,he',_⟩ := Fourier.parameter_derivatives (ν := ν) (k := m) hv (jet f)
    (fun α _ => C α) hc hm hd he (fun _ _ => integrable_const _) hC
  refine ⟨by simpa only [jet_zero] using hs,fun α hα => ?_⟩
  simpa only [jet_zero,Mixed.derivs_axis] using he' α hα

theorem parameter :
    ContDiffOn ℝ m (fun x => ∫ y, f x y ∂ν) U ∧
    ∀ α : MultiIndex d, (∑ i, α i) ≤ m →
      EqOn (derivs axis α (fun x => ∫ y, f x y ∂ν)) (fun x => ∫ y, jet f α x y ∂ν) U := by
  constructor
  · apply ho.contDiffOn_iff.mpr
    intro x hx
    obtain ⟨r,hr,hV⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
    exact (local_parameter ν ho hf hj isOpen_ball (isCompact_closedBall _ _)
      ball_subset_closedBall hV).1.contDiffAt (ball_mem_nhds x hr)
  · intro α hα x hx
    obtain ⟨r,hr,hV⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
    exact (local_parameter ν ho hf hj isOpen_ball (isCompact_closedBall _ _)
      ball_subset_closedBall hV).2 α hα (mem_ball_self hr)

end Curvature.Sharp
