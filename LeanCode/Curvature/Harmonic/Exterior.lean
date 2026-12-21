import Curvature.Harmonic.Exterior.Basic
import Curvature.Calculus.MatrixBounds
import Curvature.Geometry.RicciPolynomial.Degree

/-!
# Equations of a harmonic exterior chart

Lemma 17.67. The norms on the entries are Frobenius norms. The sharp
bound for the inverse uses the Euclidean operator norm instead. The
Christoffel and Ricci expressions are the geometric ones in the chart.

See `st:fd019-4:chart-equations`.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix Matrix.Norms.Frobenius ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic

open Atlas
open RicciCoordinates (Mat Jet part)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {r Λ : ℝ}

namespace ExteriorChart

variable (c : ExteriorChart hg r Λ) {x : X}

theorem smooth : ContDiffOn ℝ ∞ c.G c.y.target := smooth_metricMatrix hg c.chart

theorem positive (hx : x ∈ c.y.target) : (c.G x).PosDef :=
  (coordinate_metric hg c.chart).pos _ hx

theorem inv_smooth : ContDiffOn ℝ ∞ c.a c.y.target :=
  MatrixBounds.smooth_inverse c.smooth fun _ hx => (c.positive hx).det_pos.ne'

theorem inv_symm (hx : x ∈ c.y.target) : (c.a x).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (c.positive hx).inv.isHermitian

theorem inv_bound (hx : x ∈ c.y.target) : ‖euclideanOperator (c.a x)‖ ≤ Λ := by
  have hp := zero_lt_one.trans_le c.one
  refine ContinuousLinearMap.opNorm_le_bound _ hp.le fun u => ?_
  let v := euclideanOperator (c.a x) u
  have he : (c.G x).toEuclideanLin v = u := by
    change euclideanOperator (c.G x) (euclideanOperator (c.G x)⁻¹ u) = _
    rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (c.positive hx).det_pos.ne'),euclideanOperator_one]
  have hl : Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ c.G x *ᵥ v.ofLp := by
    rw [G,metric_quadratic]
    exact (c.elliptic x hx v).1
  rw [matrix_form_inner,he] at hl
  have hh := (inv_mul_le_iff₀ hp).mp (hl.trans (real_inner_le_norm v u))
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with h|h
  · rw [← h]; positivity
  exact le_of_mul_le_mul_left (by nlinarith only [hh]) h

theorem inv_partial (hx : x ∈ c.y.target) (i : Fin 3) :
    part i c.a x = -(c.a x * c.F x i * c.a x) :=
  (metricMatrix_two hg c.chart).inverse_part hx i

theorem gamma_eq (hx : x ∈ c.y.target) (k i j : Fin 3) :
    c.Γ k i j x = Chart.christoffel (coefficients c.y g) x
      (Sobolev.axis i) (Sobolev.axis j) k := by
  rw [Γ,G,RicciCoordinates.Γ_chart (metricMatrix_two hg c.chart) c.smooth hx,
    field_metricMatrix]
  rfl

theorem gamma_smooth (k i j : Fin 3) : ContDiffOn ℝ ∞ (c.Γ k i j) c.y.target := by
  have he := ((hg.chart_metric c.chart).smooth_christoffel.clm_apply
    (contDiffOn_const (c := Sobolev.axis i))).clm_apply (contDiffOn_const (c := Sobolev.axis j))
  exact ((EuclideanSpace.proj k : X →L[ℝ] ℝ).contDiff.comp_contDiffOn he).congr
    fun _ hx => c.gamma_eq hx k i j

theorem gamma_formula (k i j : Fin 3) (x : X) :
    c.Γ k i j x = (1/2:ℝ) * ∑ l, c.a x k l *
      (c.F x i j l + c.F x j i l - c.F x l i j) := rfl

theorem ricci_smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (fun x => c.R x i j) c.y.target := by
  have hc := ((hg.chart_metric c.chart).smooth_ricci.clm_apply
    (contDiffOn_const (c := Sobolev.axis i))).clm_apply (contDiffOn_const (c := Sobolev.axis j))
  exact hc.congr fun _ hx => metricMatrix_ricci hg c.chart hx i j

theorem gauge (hx : x ∈ c.y.target) (j : Fin 3) : RicciCoordinates.gauge c.G j x = 0 := by
  obtain ⟨p,hp,rfl⟩ := c.y.surjOn hx
  exact gauge_zero hg c.chart hp c.harmonic j

theorem equation (hx : x ∈ c.y.target) (i j : Fin 3) :
    (∑ a, ∑ b, c.a x a b * RicciCoordinates.hess c.G x a b i j) =
      -2 * c.R x i j + 2 * c.Q x i j :=
  RicciCoordinates.harmonic_ricci c.y.open_target (metricMatrix_two hg c.chart).regular
    (fun _ hy => c.positive hy) (fun _ hy => c.gauge hy) hx i j

theorem source_degree (i j : Fin 3) :
    RicciCoordinates.Bidegree 2 2 (fun (a : Mat 3) (F : Jet 3) => RicciCoordinates.Q a F i j) :=
  RicciCoordinates.Q_degree i j

end ExteriorChart
end Curvature.Harmonic
