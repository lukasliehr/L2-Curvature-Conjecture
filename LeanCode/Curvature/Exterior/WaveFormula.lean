import Curvature.Exterior.WaveFormula.Boundary
import Curvature.Exterior.WaveFormula.Spatial
import Curvature.Exterior.WaveFormula.Time

/-!
# Wave coefficient on a maximal phase slice

Lemma 70.33 (`st:fd094-2:wave-formula`). The directional derivatives
of the positive normal rate in the time and spatial traces cancel.
The remaining expression involves only spatial derivatives of the
normal and the metric, and the continuous second form. Its limits at
both time caps determine the scalar wave there.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.WaveFormula

open Angular (Sphere Space)
open Optical.NormalData (Event)
open RicciCoordinates (form)
open Chart (scalarLaplace)

variable {Λ R R₀ S t : ℝ} (d : ScaledPhase Λ R R₀ S)

theorem wave_inside (ht : t ∈ Ioo 0 S) (x : Space) (w : Sphere) :
    wave d t x w = scalarLaplace (metric d) (phase d w) (t,x) := by
  have hc : ContDiffOn ℝ ∞ (scalarLaplace (metric d) (phase d w)) (inside S) :=
    Chart.traceL.contDiff.comp_contDiffOn ((block d).ambient.smooth_inverse.clm_comp
      ((block d).ambient.smooth_scalarHessian (phase_inside d w)))
  have he : ContinuousAt (fun v => scalarLaplace (metric d) (phase d w) (v,x)) t :=
    (hc.continuousOn.continuousAt ((inside_open _).mem_nhds
      (show (t,x) ∈ inside S from ⟨ht,mem_univ _⟩))).comp (f := fun v => (v,x))
        (continuousAt_id.prodMk continuousAt_const)
  rw [wave,nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)]
  exact he.tendsto.limUnder_eq

theorem interior_formula (hm : Maximal d) (ht : t ∈ Ioo 0 S) (x : Space) (w : Sphere) :
    scalarLaplace (metric d) (phase d w) (t,x) =
      -(b d t x w)⁻¹ * (divergence d t x w + form (k d t x) (N d t x w) (N d t x w)) := by
  have hz : (t,x) ∈ inside S := ⟨ht,mem_univ _⟩
  rw [WaveFormula.split d w hm hz,laplace d w hz,second d ht]
  dsimp only [direction,rate]
  ring

theorem wave_limit (hm : Maximal d) (ht : t ∈ Icc 0 S) (x : Space) (w : Sphere) :
    Tendsto (fun v => scalarLaplace (metric d) (phase d w) (v,x)) (𝓝[Ioo 0 S] t)
      (𝓝 (-(b d t x w)⁻¹ * (divergence d t x w +
        form (k d t x) (N d t x w) (N d t x w)))) := by
  have hc := (coefficient_smooth d w).continuousOn
  have hm' : MapsTo (fun v => (v,x)) (Icc 0 S) (Optical.Slab.side (Icc 0 S) Space) :=
    fun _ h => ⟨h,mem_univ _⟩
  have hv := (hc.comp (continuousOn_id.prodMk continuousOn_const) hm' t ht).mono
    Ioo_subset_Icc_self
  exact hv.tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ h =>
    (interior_formula d hm h x w).symm)

theorem wave_formula (hm : Maximal d) (ht : t ∈ Icc 0 S) (x : Space) (w : Sphere) :
    wave d t x w =
      -(b d t x w)⁻¹ * (divergence d t x w + form (k d t x) (N d t x w) (N d t x w)) := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (show t ∈ closure (Ioo 0 S) by
    rwa [closure_Ioo d.time.1.ne])
  exact (wave_limit d hm ht x w).limUnder_eq

theorem wave_smooth (hm : Maximal d) (w : Sphere) :
    ContDiffOn ℝ ∞ (fun z : Event => wave d z.1 z.2 w) (Optical.Slab.side (Icc 0 S) Space) :=
  (coefficient_smooth d w).congr fun z hz => wave_formula d hm hz.1 z.2 w

end Curvature.Exterior.WaveFormula
