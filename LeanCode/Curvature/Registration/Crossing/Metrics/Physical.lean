import Curvature.Registration.Crossing.Metrics.Pull

/-!
# Physical vacuum after a change to the common coordinates

Use a representative of the physical metric near each given point.
In that representative the derivative of the inverse is the product
of the ambient chart differential with the actual manifold derivative.

See `sc:registration:crossing-cap`.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing

open Einstein (X metric spacetime jet regular)
open Sobolev (axis)
open Temporal (Model)

local notation "A" => 𝓘(ℝ,Model)
local notation "P" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {t : M → ℝ} {Y : M → X} {G : X → Chart.Form X} {V U₁ : Set X}
    {b T : ℝ} {R : ℝ → ℝ} {ψ : Model → M} {ψb : Harmonic.X → M}
    {W : Set M} {e : OpenPartialHomeomorph M Model} {y : X}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (h : CommonInverse I t Y U₁ b T R ψ ψb W e)
    (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M)) (hVac : hg.Vacuum)

include h

omit [FiniteDimensional ℝ E] in
theorem Jm_chart {a : M} (hy : y ∈ O e) (hx : Jm e y ∈ (extChartAt I a).source) :
    fderiv ℝ (extChartAt I a ∘ Jm e) y =
      (chartD I a (Jm e y)).comp (mfderiv P I (Jm e) y) := by
  have hd : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) (Jm e y) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have hj := ((Jm_smooth h).contMDiffAt ((open_O e).mem_nhds hy)).mdifferentiableAt (by simp)
  have he := mfderiv_comp y hd hj
  rw [mfderiv_eq_fderiv] at he
  exact he

include hg ha hVac

theorem physical_patch (hy : y ∈ O e) :
    ∃ D : Set X, IsOpen D ∧ y ∈ D ∧ MetricData D (g₁ I g e) := by
  let a := Jm e y
  let α := extChartAt I a
  obtain ⟨K,U,hK⟩ := hg.local_extension a a (mem_extChartAt_source _)
  let f := α ∘ Jm e
  let C := O e ∩ Jm e ⁻¹' α.source
  have hc : IsOpen C := (Jm_smooth h).continuousOn.isOpen_inter_preimage (open_O e)
    (isOpen_extChartAt_source _)
  have hα : ContMDiffOn I 𝓘(ℝ,E) ∞ α α.source := by
    unfold α
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hf : ContDiffOn ℝ ∞ f C := contMDiffOn_iff_contDiffOn.mp
    (hα.comp ((Jm_smooth h).mono inter_subset_left) inter_subset_right)
  let D := C ∩ f ⁻¹' U
  have ho : IsOpen D := hf.continuousOn.isOpen_inter_preimage hc hK.metric.isOpen
  refine ⟨D,ho,⟨⟨hy,hK.source⟩,hK.mem⟩,MetricData.pullback ho hK.metric
    (hf.mono inter_subset_left) inter_subset_right ?_ ?_ ?_⟩
  · intro z hz
    rw [Jm_chart h hz.1.1 hz.1.2]
    exact (chartD_invertible I hz.1.2).comp (Jm_invertible h hz.1.1)
  · intro z hz u v
    rw [metric₁ hg,Jm_chart h hz.1.1 hz.1.2]
    exact (hK.eval hz.1.2 hz.2 (mfderiv P I (Jm e) z u) (mfderiv P I (Jm e) z v)).symm
  · intro z hz
    ext u v
    have hi := chartD_invertible I (show Jm e z ∈ (extChartAt I a).source from hz.1.2)
    obtain ⟨u,rfl⟩ := hi.surjective u
    obtain ⟨v,rfl⟩ := hi.surjective v
    change Chart.ricci K (extChartAt I a (Jm e z)) _ _ = _
    rw [← hg.ricciValue_on ha hK hz.1.2 hz.2,SmoothMetric.ricciValue,hVac]
    rfl

theorem physical_data : MetricData (O e) (g₁ I g e) := by
  refine ⟨fun y hy => ?_,fun y hy => ?_,fun y hy => ?_⟩
  · obtain ⟨D,ho,hm,hd⟩ := physical_patch h hg ha hVac hy
    exact (hd.smooth.contDiffAt (ho.mem_nhds hm)).contDiffWithinAt
  · obtain ⟨_,_,hm,hd⟩ := physical_patch h hg ha hVac hy
    exact hd.units hm
  · obtain ⟨_,_,hm,hd⟩ := physical_patch h hg ha hVac hy
    exact hd.vacuum y hm

end Curvature.Registration.Crossing
