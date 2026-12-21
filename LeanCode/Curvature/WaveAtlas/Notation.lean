import Curvature.WaveAtlas.Notation.Equations
import Curvature.WaveAtlas.Notation.Region
import Curvature.WaveAtlas.Notation.Spaces
import Curvature.WaveAtlas.Notation.Comparisons
import Curvature.Introduction.Maximal

/-!
# Notation for the wave atlas

Definition `st:wave-atlas:notation`. The manifold input is the
original labelled `MaximalData`. The spatial Euclidean metric,
Minkowski metric and weight use the identity matrix, `Einstein.eta`
and `Weighted.weight`. The open sets use `Metric.ball` and
`Weighted.exterior`. The first derivative arrays, the wave
region and the canonical data are in the imported modules.
-/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas

open Einstein (eta point)

theorem minkowski (t : ℝ) (x : Weighted.X) :
    (point t x).ofLp ⬝ᵥ eta.val *ᵥ (point t x).ofLp = -(t^2) + ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,dotProduct,Fin.sum_univ_succ]
  simp [Einstein.eta,Einstein.symmetric,mulVec_diagonal,sq]

theorem speed_eq {Λ : ℝ} (hΛ : 1 ≤ Λ) : speed hΛ = (outer hΛ).coneSpeed := by
  let v : Weighted.X := Sobolev.axis (0 : Fin 3)
  have he : eta ∈ (outer hΛ).carrier := Einstein.eta_mem (by linarith : 1 ≤ 2*Λ)
  have hm : Einstein.ConeSpeed.velocityForm eta v = 0 :=
    (minkowski 1 v).trans (by simp [v])
  have hu := (outer hΛ).null_speed he v hm
  rw [show ‖v‖ = 1 from Sobolev.norm_axis _] at hu
  exact max_eq_right hu

theorem speed_maximum {Λ : ℝ} (hΛ : 1 ≤ Λ) : IsGreatest
    {c : ℝ | ∃ z ∈ coefficients (2*Λ), ∃ x : Weighted.X,
      Einstein.ConeSpeed.velocityForm z x = 0 ∧ ‖x‖ = c} (speed hΛ) := by
  refine ⟨?_,?_⟩
  · rw [speed_eq hΛ]
    exact speed_attained hΛ
  · rintro _ ⟨z,hz,v,hv,rfl⟩
    exact causal_speed hΛ hz hv.le

end Curvature.WaveAtlas
