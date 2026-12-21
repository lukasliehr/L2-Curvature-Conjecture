import Curvature.ClassicalLapse.Family
import Curvature.Geometry.VolumeEvolution.Density
import Curvature.Measure.Coarea.FoliationChart.Volume
import Curvature.Measure.Coarea.Background.Interval

/-!
# Fixed volume of a normal-flow family

Part 20, `st:classical-lapse:measure`. In each smooth chart Jacobi's
formula and the vanishing trace give constant determinant. Continuity
retains both time endpoints, and equality of Borel measures determines
the completed measurable structure and the completed measure.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.Family
open Harmonic (X volumeMeasure)
open Chart (gram gram_apply)
open Curvature.Atlas (coefficients coordinateBasis coefficients_apply)
local notation "I" => 𝓘(ℝ,X)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] {N : ℕ} {A : Atlas M N}
    {a b base : ℝ} (F : Family A a b base) {χ : OpenPartialHomeomorph M X}

theorem density_eq (hχ : χ ∈ maximalAtlas I ∞ M) {y : X} (hy : y ∈ χ.target)
    (t : ℝ) (ht : t ∈ Icc a b) :
    √(gram (coefficients χ (F.g t) y) (e).toBasis).det =
      √(gram (coefficients χ (F.g base) y) (e).toBasis).det := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  let G := fun u => gram (coefficients χ (F.g u) (χ p)) (e).toBasis
  let K := fun u => gram (coefficients χ (F.k u) (χ p)) (e).toBasis
  let B := coordinateBasis hχ hp (e).toBasis
  have he (u) (hu : u ∈ Icc a b) (i j) :
      HasDerivWithinAt (fun s => G s i j) (-2 * F.n u p * K u i j) (Icc a b) u := by
    simp only [G,K,gram_apply,coefficients_apply hχ hp]
    exact F.evolution _ hu p _ _
  have hc : ContinuousOn (fun u => √(G u).det) (Icc a b) := by
    apply ContinuousOn.sqrt
    simp only [Matrix.det_apply']
    exact continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun _ _ => fun s hs => (he s hs _ _).continuousWithinAt)
  have hd (u) (hu : u ∈ Ioo a b) : HasDerivAt (fun s => √(G s).det) 0 u := by
    have hu' := Ioo_subset_Icc_self hu
    have hpos : 0 < (G u).det := by
      have hh := (F.metric u hu').chart_metric hχ
      exact gram_det_positive (e).toBasis _ (hh.symm _ hy) (fun v hv => by
        rw [ContinuousLinearMap.toBilinForm_apply,coefficients_apply hχ hp]
        exact (F.metric u hu').positive _ _ ((map_ne_zero_iff _
          (Curvature.Atlas.differential hχ hp).symm.injective).mpr hv))
    have htr : ((G u)⁻¹ * K u).trace = 0 := by
      have hi : Initial.inverseGram (F.metric u hu') B = (G u)⁻¹ := by
        rw [Initial.inverseGram,(F.metric u hu').gram_in_chart hχ hp]
      rw [← F.trace u hu' p,Initial.trace_components _ _ B,hi,Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply,Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show K u j i = F.k u p (B j) (B i) by
        rw [show K u = gram (coefficients χ (F.k u) (χ p)) (e).toBasis from rfl,gram_apply,coefficients_apply hχ hp]; rfl,
        F.symmetric u hu' p]
    have hd := NormalFoliation.density_derivative (A := G) (K := K u) (a := F.n u p) hpos
      (fun i j => (he u hu' i j).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    simpa only [htr,mul_zero,zero_mul] using hd
  exact (Coarea.constant_of_zero_derivative hc hd t ht).trans
    (Coarea.constant_of_zero_derivative hc hd base F.base_mem).symm

theorem measure_chart (hχ : χ ∈ maximalAtlas I ∞ M) (t : ℝ) (ht : t ∈ Icc a b) :
    (volumeMeasure (F.metric t ht)).restrict χ.source =
      (volumeMeasure (F.metric base F.base_mem)).restrict χ.source := by
  have hw : Coarea.weightedVolume e hχ (F.g t) = Coarea.weightedVolume e hχ (F.g base) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
    rw [Coarea.density_formula e (F.metric t ht) hχ hy,
      Coarea.density_formula e (F.metric base F.base_mem) hχ hy,F.density_eq hχ hy t ht]
  exact (Coarea.map_chart_symm e (F.metric t ht) hχ).symm.trans
    ((congrArg (fun μ : Measure X => μ.map χ.symm) hw).trans
      (Coarea.map_chart_symm e (F.metric base F.base_mem) hχ))

theorem measure_eq (t : ℝ) (ht : t ∈ Icc a b) :
    volumeMeasure (F.metric t ht) = volumeMeasure (F.metric base F.base_mem) := by
  apply measure_ext_of_open_cover (fun i => (A.chart i).open_source)
    (iUnion_eq_univ_iff.mpr fun p => by obtain ⟨i,hi,_⟩ := A.cover p; exact ⟨i,hi⟩)
  intro i U _ hs
  rw [← Measure.restrict_eq_self _ hs,F.measure_chart (A.atlas i) t ht,
    Measure.restrict_eq_self _ hs]

theorem complete_eq (t : ℝ) (ht : t ∈ Icc a b) :
    (∀ s : Set M, NullMeasurableSet s (volumeMeasure (F.metric t ht)) ↔
      NullMeasurableSet s (volumeMeasure (F.metric base F.base_mem))) ∧
    ∀ s : Set M, (volumeMeasure (F.metric t ht)).completion s =
      (volumeMeasure (F.metric base F.base_mem)).completion s := by
  rw [F.measure_eq t ht]
  exact ⟨fun _ => Iff.rfl,fun _ => rfl⟩

end Curvature.ClassicalLapse.Family
