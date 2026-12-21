import Curvature.Geometry.NormalLapse.Traces
import Curvature.Geometry.VolumeEvolution
import Curvature.Measure.Coarea.Temporal.Volume

/-!
# Equality of the pullback volumes at all times

For `st:a30-smooth-trace:normal-lapse`, use the volume derivative on a
local zero-shift extension. Maximality on the physical side makes the
within-derivative zero. The same proof includes both end faces.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open Atlas Chart
open NormalFoliation (time space)

local notation "L" => Harmonic.X
local notation "S" => 𝓘(ℝ,Harmonic.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace Harmonic.X N] [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N L}
    {s : ℝ} {x : N} [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,Harmonic.X) ∞ N]
    (P : Product (V := Harmonic.X) I g J t X)

open MeasureTheory
open scoped ENNReal Real

namespace Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ L)

theorem density_deriv (hH : P.Maximal) (hχ : χ ∈ maximalAtlas S ∞ N)
    (hs : s ∈ J.carrier) (hx : x ∈ χ.source) :
    HasDerivWithinAt
      (fun r => √(gram (coefficients χ (G I g X r) (χ x)) b.toBasis).det) 0 J.carrier s := by
  obtain ⟨C,hw⟩ := P.patch hχ hs hx
  have hd := C.block.volume_evolution hw b.toBasis
  rw [C.mean_eq P hχ hs hx hw,hH ⟨s,hs⟩ x,mul_zero,zero_mul] at hd
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hs
  filter_upwards [self_mem_nhdsWithin,C.time_mem hw] with r hr hu
  dsimp only [NormalFoliation.density]
  rw [C.spatial _ hr _ hx hu]

theorem density_eq (hH : P.Maximal) (hχ : χ ∈ maximalAtlas S ∞ N)
    (s r : J) {y : L} (hy : y ∈ χ.target) :
    √(gram (coefficients χ (G I g X s) y) b.toBasis).det =
      √(gram (coefficients χ (G I g X r) y) b.toBasis).det := by
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  let F := fun u => √(gram (coefficients χ (G I g X u) (χ x)) b.toBasis).det
  have hd (u) (hu : u ∈ J.carrier) : HasDerivWithinAt F 0 J.carrier u :=
    P.density_deriv b hH hχ hu hx
  have he (u) (hu : u ∈ J.carrier) : fderivWithin ℝ F J.carrier u = 0 := by
    rw [(hd u hu).hasFDerivWithinAt.fderivWithin (J.uniqueDiff _ hu)]
    simp
  exact J.connected.convex.is_const_of_fderivWithin_eq_zero (f := F)
    (fun u hu => (hd u hu).differentiableWithinAt) he s.property r.property

variable [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

theorem volume_restrict (hH : P.Maximal) (hχ : χ ∈ maximalAtlas S ∞ N)
    (s r : J) :
    ((P.slice_metric s.property).toSmoothMetric.volumeMeasure b).restrict χ.source = ((P.slice_metric r.property).toSmoothMetric.volumeMeasure b).restrict χ.source := by
  have hw : Coarea.weightedVolume b hχ (G I g X s) = Coarea.weightedVolume b hχ (G I g X r) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
    rw [Coarea.density_formula b (P.slice_metric s.property) hχ hy,
      Coarea.density_formula b (P.slice_metric r.property) hχ hy,P.density_eq b hH hχ s r hy]
  exact (Coarea.map_chart_symm b (P.slice_metric s.property) hχ).symm.trans
    ((congrArg (fun μ : Measure L => μ.map χ.symm) hw).trans
      (Coarea.map_chart_symm b (P.slice_metric r.property) hχ))

/-- The pullbacks of the induced Borel measures to the fixed manifold
coincide for every pair of times, including endpoints. -/
theorem volume_eq (hH : P.Maximal) (s r : J) :
    (P.slice_metric s.property).toSmoothMetric.volumeMeasure b = (P.slice_metric r.property).toSmoothMetric.volumeMeasure b := by
  apply measure_ext_of_open_cover (fun x : N => (chartAt L x).open_source)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x,mem_chart_source _ _⟩)
  intro x A _ hs
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  rw [← Measure.restrict_eq_self _ hs,P.volume_restrict b hH hc s r,
    Measure.restrict_eq_self _ hs]

end Product
end Curvature.NormalLapse
