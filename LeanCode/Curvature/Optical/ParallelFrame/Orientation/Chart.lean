import Curvature.Optical.Transported.Regular
import Curvature.Optical.ClosedData.Regular
import Curvature.Optical.ParallelFrame.ODE

/-!
# Continuity of the transported volume in a positive chart

For `st:fd096-1:frame-evolution` the screen columns are paired
with the time normal and the unit level normal. Both the chart
metric and all four columns have continuous representatives on
the closed side, even at the initial and final times.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ParallelFrame

open Sharp (X)
open Sharp.Frame (Basis₂)
open ClosedData

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def volumeIn (b : Basis (Fin 4) ℝ (ℝ × E))
    (p : Chart.Form (ℝ × E) × (Fin 4 → ℝ × E)) :=
  Real.sqrt |(Matrix.of fun i j => p.1 (b i) (b j)).det| * b.det p.2

theorem volumeIn_continuous (b : Basis (Fin 4) ℝ (ℝ × E)) :
    Continuous (volumeIn b) := by
  apply Continuous.mul
  · exact (continuous_matrix (fun i j =>
      (continuous_fst.clm_apply continuous_const).clm_apply continuous_const)).matrix_det.abs.sqrt
  simp only [Basis.det_apply]
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  simp only [Basis.toMatrix_apply]
  exact (b.coord i).toContinuousLinearMap.continuous.comp
    ((continuous_apply j).comp continuous_snd)

variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} {d : ClosedData 0 s E M} {x : ℝ × X → M} {u : ℝ}
    (P : Transported d univ x u) {z : ℝ × X} {ρ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)

def columns (P : Transported d univ x u) (ρ : OpenPartialHomeomorph M E)
    (e : ℝ → X → Basis₂) (z : ℝ × X) : Fin 4 → ℝ × E :=
  ![d.TIn ρ (P.ΦIn ρ z), (0,d.VIn ρ (P.ΦIn ρ z)),
    P.ZIn ρ z (e z.1 z.2 0), P.ZIn ρ z (e z.1 z.2 1)]

theorem volumeIn_along (b : Basis (Fin 4) ℝ (ℝ × E))
    (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ strip s) (hx : x z ∈ ρ.source)
    {e : ℝ → X → Basis₂}
    (he : ∀ i, ContinuousOn (fun q : ℝ × X => e q.1 q.2 i) (strip s)) :
    ContinuousWithinAt (fun q => volumeIn b (d.metricIn ρ (P.ΦIn ρ q),columns P ρ e q))
      (strip s) z := by
  have hp : z ∈ P.domain := ⟨hz,mem_univ _⟩
  have hq := P.mem hp
  have hf := P.smooth_ΦIn hρ hp hx
  have hg := ((d.metricIn_ext hρ hq.1 hx).comp (f := P.ΦIn ρ) (x := z) hf hz (P.maps ρ)).regular hz
  have ht := ((d.TIn_ext hρ hq.1 hx).comp (f := P.ΦIn ρ) (x := z) hf hz (P.maps ρ)).regular hz
  have hv := ((d.VIn_ext hρ hq hx).comp (f := P.ΦIn ρ) (x := z) hf hz (P.maps ρ)).regular hz
  have hZ : ContinuousWithinAt (P.ZIn ρ) (strip s) z :=
    (((hf.derivative (unique d.lt)).regular hz).continuousWithinAt).clm_comp
      continuousWithinAt_const
  have hc : ContinuousWithinAt (columns P ρ e) (strip s) z := by
    refine continuousWithinAt_pi.mpr fun i => ?_
    fin_cases i
    · exact ht.continuousWithinAt
    · exact continuousWithinAt_const.prodMk hv.continuousWithinAt
    · exact hZ.clm_apply (he 0 _ hz)
    · exact hZ.clm_apply (he 1 _ hz)
  exact (volumeIn_continuous b).continuousAt.comp_continuousWithinAt
    (hg.continuousWithinAt.prodMk hc)

end Curvature.Optical.ParallelFrame
