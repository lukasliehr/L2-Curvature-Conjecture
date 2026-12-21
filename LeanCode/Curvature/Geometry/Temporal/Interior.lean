import Curvature.Geometry.Temporal.Interior.Derivatives

/-!
# Evolution in the time interior of a temporal spacetime

Step 1 of `st:fd010-1:normal-velocity`. Apply the open normal-chart
theorem with one time derivative to the local ambient metric. The
line derivatives below are ordinary component derivatives, so the two
frame equations subtract the Christoffel term in the moving chart.
The intrinsic fields on the right are those of the given normal
parametrization.
-/

open Filter Set Manifold IsManifold
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal.Parametrization

open Harmonic (X)
open Chart (Form christoffel)
open NormalEvolution (time space hessian laplacian contract normSq)
open AlongMap (part)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [IsManifold I ∞ M] [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t)
    {χ : OpenPartialHomeomorph N X} {a : M} {z : Model}
    {B : E → Form E} {U : Set E}

theorem interior_evolution (hχ : χ ∈ maximalAtlas S ∞ N)
    (hz : z ∈ interior J.carrier ×ˢ χ.target)
    (A : MetricRepresentative I g a (inLabels F χ z) B U) :
    let y := extChartAt I a (inLabels F χ z)
    (P.K h χ z).IsSymm ∧
    (∀ i, HasLineDerivAt ℝ (P.e χ a i)
      (part (space i) (P.n χ) z • P.T χ a z +
        P.n χ z • (part (space i) (P.T χ a) z + christoffel B y (P.e χ a i z) (P.T χ a z)) -
        christoffel B y (P.n χ z • P.T χ a z) (P.e χ a i z)) z (time 3)) ∧
    HasLineDerivAt ℝ (P.T χ a)
      ((∑ i, ∑ j, ((P.G χ z)⁻¹ i j * part (space i) (P.n χ) z) • P.e χ a j z) -
        christoffel B y (P.n χ z • P.T χ a z) (P.T χ a z)) z (time 3) ∧
    (∀ i j, HasLineDerivAt ℝ (fun w => P.G χ w i j)
      (-2*P.n χ z * P.K h χ z i j) z (time 3)) ∧
    (∀ i j, HasLineDerivAt ℝ (fun w => (P.G χ w)⁻¹ i j)
      (2*P.n χ z * ((P.G χ z)⁻¹ * P.K h χ z * (P.G χ z)⁻¹) i j) z (time 3)) ∧
    (∀ i j, HasLineDerivAt ℝ (fun w => P.K h χ w i j)
      (-hessian (P.G χ) (P.n χ) z i j + P.n χ z * P.electricMatrix h χ z i j -
        P.n χ z * (P.K h χ z * (P.G χ z)⁻¹ * P.K h χ z) i j) z (time 3)) ∧
    HasLineDerivAt ℝ (fun w => contract (P.G χ w) (P.K h χ w))
      (-laplacian (P.G χ) (P.n χ) z + P.n χ z * normSq (P.G χ z) (P.K h χ z) +
        P.n χ z * P.normalRicci h χ z) z (time 3) := by
  intro y
  obtain ⟨C,O,hzo,R,hc⟩ := Interior.patch P hχ hz A
  obtain ⟨hs,he,ht,hg,hi,hk,hm⟩ := NormalEvolution.normal_second_form
    (R.data h) (Interior.smooth R.metric) hzo
  have hG := R.metric_germ hzo
  have hK := R.second_germ h hzo
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← hK.eq_of_nhds]
    exact hs
  · intro i
    have hu := he i
    rw [R.tangent_cov hzo,R.normal_spatial_cov hzo,hc] at hu
    have hv : part (time 3) (P.e χ a i) z =
        part (space i) (P.n χ) z • P.T χ a z +
          P.n χ z • (part (space i) (P.T χ a) z + christoffel B y (P.e χ a i z) (P.T χ a z)) -
          christoffel B y (P.n χ z • P.T χ a z) (P.e χ a i z) :=
      eq_sub_iff_add_eq.mpr hu
    rw [← hv]
    exact (R.e_diff hzo i).lineDifferentiableAt.hasLineDerivAt
  · rw [R.normal_cov hzo,hc,hG.eq_of_nhds] at ht
    simp_rw [R.tangent hzo] at ht
    have hv : part (time 3) (P.T χ a) z =
        (∑ i, ∑ j, ((P.G χ z)⁻¹ i j * part (space i) (P.n χ) z) • P.e χ a j z) -
          christoffel B y (P.n χ z • P.T χ a z) (P.T χ a z) :=
      eq_sub_iff_add_eq.mpr ht
    rw [← hv]
    exact (R.normal_diff h hzo).lineDifferentiableAt.hasLineDerivAt
  · intro i j
    rw [← hK.eq_of_nhds]
    exact (hg i j).congr_of_eventuallyEq
      (hG.symm.mono fun _ hw => congrArg (fun G => G i j) hw)
  · intro i j
    have hu := hi i j
    rw [hG.eq_of_nhds,hK.eq_of_nhds] at hu
    exact hu.congr_of_eventuallyEq
      (hG.symm.mono fun _ hw => congrArg (fun G : RicciCoordinates.Mat 3 => G⁻¹ i j) hw)
  · intro i j
    have hu := hk i j
    rw [Interior.hessian_germ hG,R.electric_eq h hzo,hK.eq_of_nhds,hG.eq_of_nhds] at hu
    exact hu.congr_of_eventuallyEq
      (hK.symm.mono fun _ hw => congrArg (fun K => K i j) hw)
  · rw [Interior.laplacian_germ hG,hG.eq_of_nhds,hK.eq_of_nhds] at hm
    erw [R.ricci_eq h hzo] at hm
    apply hm.congr_of_eventuallyEq
    filter_upwards [hG,hK] with w hw hw'
    exact congrArg₂ contract hw.symm hw'.symm

end Curvature.Temporal.Parametrization
