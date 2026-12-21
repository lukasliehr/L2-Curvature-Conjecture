import Curvature.Einstein.Harmonic
import Curvature.Einstein.Ricci.Open

/-!
# Translation of wave-coordinate equations

For `st:fd203-3:images` cartesian translations preserve the Ricci
tensor and the coordinate wave equations. Translation commutes with
the total Fréchet derivative, including at a point of nondifferentiability.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Translation

open Einstein (X Sym metric coordinate scalarWave)

private theorem shift (G : X → Chart.Form X) (p : X) :
    Chart.christoffel (fun w => G (w+p)) = fun z => Chart.christoffel G (z+p) := by
  funext z
  rw [Chart.christoffel,Chart.christoffel,fderiv_comp_add_right]

theorem ricci (G : X → Sym 4) (p z : X) :
    Chart.ricci (metric (fun w => G (w+p))) z = Chart.ricci (metric G) (z+p) := by
  change Chart.ricci (fun w => metric G (w+p)) z = _
  unfold Chart.ricci Chart.ricciEnd
  rw [shift,Chart.curvatureOp,Chart.curvatureOp,fderiv_comp_add_right]

theorem wave (G : X → Sym 4) (p z : X) (i : Fin 4) :
    scalarWave (fun w => G (w+p)) (coordinate i) z =
      scalarWave G (coordinate i) (z+p) := by
  have he : Einstein.jet (fun w => G (w+p)) z = Einstein.jet G (z+p) := by
    funext j
    rw [Einstein.jet,Einstein.jet,fderiv_comp_add_right]
  rw [Einstein.wave_coordinate,Einstein.wave_coordinate,he]

end Curvature.WaveAtlas.Translation
