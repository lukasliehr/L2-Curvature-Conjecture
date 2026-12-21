import Curvature.Graph.ExactH.Classical
import Curvature.Geometry.InclusionScaling.Regular
import Curvature.Introduction.Maximal.Constraints

/-!
# The graph trace as the intrinsic trace of the second form

For `st:graph-a:exact-H` the pointwise immersion and its normal in
an extended ambient chart determine the intrinsic second form.
Only their germs in spatial parameters are used. The contraction
is the same one as in the trace constraint on maximal data.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
variable {G : MetricField} {Z : WaveMap} {O : Set Einstein.X} {f : X → ℝ} {x : X}
    {H M N : Type*} [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace H N] [IsManifold S ∞ M]
    {J : ModelWithCorners ℝ Einstein.X H} [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : DivCurl.TimeOrientation J g} {ψ : X → M} {a : N}
    (h : Hypersurface.Spacelike (E := X) g j T o)
    (hψ : MDifferentiableAt S S ψ x)
    (hG : MetricRepresentative J g a (j (ψ x)) G O)
    (hZ : DifferentiableAt ℝ Z (f x,x)) (hf : DifferentiableAt ℝ f x)
    (he : extChartAt J a ∘ j ∘ ψ =ᶠ[𝓝 x] immersion Z f)
    (hn : (fun y => chartD J a (j (ψ y)) (T (ψ y))) =ᶠ[𝓝 x]
      fun y => normal G Z (f y,y) (fderiv ℝ f y))

include h hψ hG hZ hf he

omit [IsManifold S ∞ M] in
theorem tangent_in_chart (i : Fin 3) :
    chartD J a (j (ψ x)) (mfderiv S J j (ψ x) (mfderiv S S ψ x (axis i))) =
      tangent Z (f x,x) (fderiv ℝ f x) i :=
  (h.position_deriv hψ hG.source (axis i)).symm.trans
    ((DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _).trans (immersion_derivative hZ hf i))

omit [IsManifold S ∞ M] in
theorem induced_in_chart (i k : Fin 3) :
    inducedField S J j g (ψ x) (mfderiv S S ψ x (axis i)) (mfderiv S S ψ x (axis k)) =
      induced G Z (f x,x) (fderiv ℝ f x) i k := by
  have hx : extChartAt J a (j (ψ x)) = Z (f x,x) := he.eq_of_nhds
  rw [inducedField_apply,← hG.eval hG.source hG.mem,tangent_in_chart h hψ hG hZ hf he,
    tangent_in_chart h hψ hG hZ hf he,hx]
  rfl

include hn

omit [IsManifold S ∞ M] in
theorem second_in_chart (i k : Fin 3) :
    let z := (f x,x)
    let p := fderiv ℝ f x
    let B := fun y => normal G Z (f y,y) (fderiv ℝ f y)
    h.k (ψ x) (mfderiv S S ψ x (axis i)) (mfderiv S S ψ x (axis k)) =
      -G (Z z) (fderiv ℝ B x (axis i) +
        Chart.christoffel G (Z z) (tangent Z z p i) (B x)) (tangent Z z p k) := by
  intro z p B
  have hx : extChartAt J a (j (ψ x)) = Z (f x,x) := he.eq_of_nhds
  have hd := h.derivative_chart hψ hG (axis i)
  dsimp only at hd
  rw [he.fderiv_eq (𝕜 := ℝ),hn.fderiv_eq (𝕜 := ℝ),immersion_derivative hZ hf] at hd
  rw [h.k_apply,← hG.eval hG.source hG.mem,hd,tangent_in_chart h hψ hG hZ hf he,
    he.eq_of_nhds,hn.eq_of_nhds,hx]
  rfl

theorem intrinsic_mean (hi : (mfderiv S S ψ x).IsInvertible) :
    Initial.trace h.spatial h.k (ψ x) = mean G Z f x := by
  obtain ⟨L,hL⟩ := hi
  let b := Initial.basis.map L.toLinearEquiv
  have hb (i : Fin 3) : b i = mfderiv S S ψ x (axis i) := by
    change L.toContinuousLinearMap (Initial.basis i) = _
    rw [hL]
    simp [Initial.basis,axis]
  have hm : Initial.inverseGram h.spatial b =
      (induced G Z (f x,x) (fderiv ℝ f x))⁻¹ := by
    unfold Initial.inverseGram
    congr 1
    ext i k
    rw [Matrix.of_apply,hb,hb]
    exact induced_in_chart h hψ hG hZ hf he i k
  rw [Initial.trace_components _ _ b,hm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hb,hb,second_in_chart h hψ hG hZ hf he hn]

end Curvature.Graph
