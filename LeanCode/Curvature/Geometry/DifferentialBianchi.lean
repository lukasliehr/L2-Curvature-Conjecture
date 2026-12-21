import Curvature.Geometry.DifferentialBianchi.Components
import Curvature.Measure.ChartDensity.Induced

/-!
# Differential and contracted Bianchi identities

`sc:geometry:bianchi`. The two contractions and the endomorphism
identity are in `DifferentialBianchi.Ambient`. To deduce vacuum
divergence, differentiate on the actual side of a chart, also at a
boundary point. No vacuum equation is imposed on the extension.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.SmoothMetric
open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {g : BilinearField I M} (hg : SmoothMetric I g) {p : M}

variable {W : Set M}

theorem ricciJet_one_zero (ha : HasChartExtensions I I (id : M → M))
    (ho : IsOpen W) (hv : hg.VacuumOn W) (hp : p ∈ W) :
    hg.ricciJet 1 p = 0 := by
  obtain ⟨U,hP⟩ := hg.representative_spec p
  let χ := extChartAt I p
  let G := hg.representative p
  have ht : χ p ∈ χ.target := mem_extChartAt_target p
  have hc : Tendsto χ.symm (𝓝[χ.target] (χ p)) (𝓝 p) := by
    have hh := (continuousOn_extChartAt_symm p) (χ p) ht
    change Tendsto χ.symm (𝓝[χ.target] (χ p)) (𝓝 (χ.symm (χ p))) at hh
    rwa [χ.left_inv hP.source] at hh
  have he : ricci G =ᶠ[𝓝[χ.target] (χ p)] 0 := by
    filter_upwards [self_mem_nhdsWithin, hc.eventually (ho.eventually_mem hp),
      mem_nhdsWithin_of_mem_nhds (hP.metric.isOpen.mem_nhds hP.mem)] with y hy hw hu
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
    change χ.symm (χ q) ∈ W at hw
    rw [χ.left_inv hq] at hw
    ext v w
    obtain ⟨v,rfl⟩ := (chartD_invertible I hq).surjective v
    obtain ⟨w,rfl⟩ := (chartD_invertible I hq).surjective w
    have hr := hg.ricciValue_on ha hP hq hu v w
    rw [ricciValue, hv q hw] at hr
    exact hr.symm
  have hd := (hP.metric.smooth_ricci.contDiffAt
    (hP.metric.isOpen.mem_nhds hP.mem)).differentiableAt (by simp)
  have he' : fderiv ℝ (ricci G) (χ p) = 0 := by
    rw [← fderivWithin_eq_fderiv (uniqueDiffWithinAt_extChartAt_target p) hd,
      he.fderivWithin_eq (he.eq_of_nhdsWithin ht)]
    simp
  ext v
  have hz : v = ![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
  change hg.ricciJet 1 p v = 0
  rw [hz,hg.ricciJet_one,formD_apply hd]
  rw [he', he.eq_of_nhdsWithin ht]
  simp

/-- On an open vacuum patch the divergence vanishes for an arbitrary
frame in the tangent space, including the transverse direction at a face. -/
theorem vacuum_divergence (ha : HasChartExtensions I I (id : M → M))
    (ho : IsOpen W) (hv : hg.VacuumOn W) (hp : p ∈ W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ (TangentSpace I p))
    (v w z : TangentSpace I p) :
    let Q := Matrix.of fun i j => g p (b i) (b j)
    (∑ i, ∑ j, Q⁻¹ i j * hg.jet 1 p ![b i,b j,v,w,z]) = 0 := by
  exact (hg.contracted_curvature b v w z).trans (by rw [hg.ricciJet_one_zero ha ho hv hp]; simp)

end Curvature.SmoothMetric

namespace Curvature.SmoothMetric

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} (hg : SmoothMetric 𝓘(ℝ,E) g) {p : M}
    [Fintype ι] [DecidableEq ι]

local notation "I" => 𝓘(ℝ,E)

/-- In an ordinary smooth atlas no extension hypotheses are needed. -/
theorem contracted_bianchi_smooth (b : Basis ι ℝ (TangentSpace I p)) (v : TangentSpace I p) :
    let Q := Matrix.of fun i j => g p (b i) (b j)
    (∑ i, ∑ j, Q⁻¹ i j * hg.ricciJet 1 p ![b i,b j,v]) =
      1/2 * mvfderiv I hg.scalar p v :=
  hg.contracted_bianchi (chartExtensions_of_smooth contMDiff_id) b v

theorem vacuum_divergence_smooth {W : Set M} (ho : IsOpen W)
    (hv : hg.VacuumOn W) (hp : p ∈ W) (b : Basis ι ℝ (TangentSpace I p))
    (v w z : TangentSpace I p) :
    let Q := Matrix.of fun i j => g p (b i) (b j)
    (∑ i, ∑ j, Q⁻¹ i j * hg.jet 1 p ![b i,b j,v,w,z]) = 0 :=
  hg.vacuum_divergence (chartExtensions_of_smooth contMDiff_id) ho hv hp b v w z

end Curvature.SmoothMetric
