import Curvature.Initial.ConnectionTrace.Array

/-! # The Christoffel symbols of the induced metric -/

open Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real
noncomputable section

namespace Curvature.Initial.ConnectionTrace

open Parabolic.Graph
open RicciCoordinates (Mat form grad)
open Sobolev (axis Domain)
open SpatialBounds (partialLength gammaChange gammaConnection induced Bγ)

theorem leaf {g : Field} {f : Label → ℝ} {w : Label}
    (hp : ∀ x, (g x).PosDef) (h : EntireGraph.Comparable (g (Φ f w)))
    (hs : ‖slope f w‖ ≤ 1) (hm : ContDiff ℝ ∞ (induced g f w.1)) :
    gammaConnection g f w ≤ 18 * gammaChange g f w := by
  let G := induced g f w.1
  have hu (y) : (G y).PosDef := gamma_positive (hp _) _
  have hd : RicciCoordinates.Metric₂ G univ := ⟨isOpen_univ,
    hm.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
    fun y _ => Matrix.isHermitian_iff_isSymm.mp (hu y).isHermitian,
    fun y _ => (hu y).det_pos.ne'⟩
  let T := Chart.christoffel (RicciCoordinates.field G) w.2
  let A := gammaChange g f w
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have he (i j k : Fin 2) : |T (axis i) (axis j) k| ≤ 6*A := by
    change |T (RicciCoordinates.axis i) (RicciCoordinates.axis j) k| ≤ _
    unfold T
    rw [← RicciCoordinates.Γ_chart hd hm.contDiffOn (mem_univ w.2)]
    refine (Γ_bound G w.2 (hu _) (fun v => (EntireGraph.bounds h hs v).1) k i j).trans_eq ?_
    norm_num [A,gammaChange,G]
  have hv (i j) : ‖T (axis i) (axis j)‖^2 ≤ 2*(6*A)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (square_sum (he i j)).trans_eq (by norm_num)
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) ha,?_⟩
  refine (sum₂ fun i => sum₂ (hv i)).trans ?_
  change _ ≤ (18*A)^2
  nlinarith [sq_nonneg A]

end Curvature.Initial.ConnectionTrace
