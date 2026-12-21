import Curvature.Einstein.ConstraintFields
import Curvature.Introduction.Maximal
import Curvature.Harmonic.Exterior.Orders.Coordinates
import Curvature.Hypersurface.SignedTraces

/-!
# Maximal data in an exterior coordinate chart

Step 3 of `st:fe001-1:waves`. The time reversal changes the sign of the
second form and of its trace, preserving its squared length. The
Christoffel and Ricci expressions depend only on the metric near the
point, even when the representative is modified on both collars.
-/

open Filter Module Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.EndWaves.Constraints

open Atlas
open Weighted (X)
open ConstraintFields
open RicciCoordinates (Γ part)

variable {O : Set X} {h h' k : ConstraintFields.Field}

theorem gamma_local (ho : IsOpen O) (he : EqOn h h' O) (a i j : Fin 3) :
    EqOn (Γ h a i j) (Γ h' a i j) O := by
  intro x hx
  have hd := (he.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  have hg : RicciCoordinates.grad h x = RicciCoordinates.grad h' x := by
    funext l
    exact DFunLike.congr_fun hd (RicciCoordinates.axis l)
  rw [Γ,Γ,he hx,hg]

theorem ricci_local (ho : IsOpen O) (he : EqOn h h' O) :
    EqOn (RicciCoordinates.ricci h) (RicciCoordinates.ricci h') O := by
  intro x hx
  have hΓ (a i j) := gamma_local ho he a i j hx
  have hd (a i j) := ((gamma_local ho he a i j).eventuallyEq_of_mem
    (ho.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  simp only [RicciCoordinates.ricci,part,hΓ,hd]

variable (D : MaximalData) {s Λ : ℝ} (c : Harmonic.ExteriorChart D.metric s Λ)
    {p : D.M}

theorem second_regular :
    Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField D.k) c.y.source :=
  fun χ hχ i j => (D.k_regular χ hχ i j).mono (fun _ hz => ⟨hz.1,mem_univ _⟩)

theorem second_entry (hp : p ∈ c.y.source) (i j : Fin 3) :
    c.J D.k (c.y p) i j =
      D.k p (coordinateBasis c.chart hp Initial.basis i)
        (coordinateBasis c.chart hp Initial.basis j) := by
  rw [Harmonic.ExteriorChart.J,Harmonic.metricMatrix,Matrix.of_apply,
    coefficients_apply c.chart hp,coordinateBasis_apply,coordinateBasis_apply]
  simp [Initial.basis,Sobolev.axis]

theorem second_symm {x : X} (hx : x ∈ c.y.target) : (c.J D.k x).IsSymm := by
  obtain ⟨p,hp,rfl⟩ := c.y.surjOn hx
  refine Matrix.IsSymm.ext fun i j => ?_
  rw [second_entry D c hp, second_entry D c hp,D.symmetric]

theorem inverse_gram (hp : p ∈ c.y.source) :
    Initial.inverseGram D.metric (coordinateBasis c.chart hp Initial.basis) =
      (c.G (c.y p))⁻¹ := by
  rw [Initial.inverseGram,Harmonic.ExteriorChart.G,← Harmonic.gram_metricMatrix]
  apply congrArg Inv.inv
  ext i j
  rw [Matrix.of_apply,Chart.gram_apply,coefficients_apply c.chart hp]
  rfl

theorem trace_zero (hp : p ∈ c.y.source) : trace c.G (-c.J D.k) (c.y p) = 0 := by
  have ht := D.maximal p
  rw [Initial.trace_components D.metric D.k (coordinateBasis c.chart hp Initial.basis),
    inverse_gram D c hp] at ht
  simp only [trace,Pi.neg_apply,Matrix.neg_apply,second_entry D c hp,mul_neg,
    Finset.sum_neg_distrib,ht,neg_zero]

theorem normSq_eq (hp : p ∈ c.y.source) :
    normSq c.G (-c.J D.k) (c.y p) = Initial.normSq D.metric D.k p := by
  rw [Initial.normSq_components D.metric D.k (coordinateBasis c.chart hp Initial.basis),
    inverse_gram D c hp]
  simp only [normSq,Pi.neg_apply,Matrix.neg_apply,second_entry D c hp,mul_neg,neg_mul,neg_neg]

theorem scalar_eq (hp : p ∈ c.y.source) : scalar c.G (c.y p) = D.metric.scalar p := by
  rw [(Hypersurface.traces_inChart D.metric.toSmoothMetric c.chart hp).2,
    (D.metric.chart_metric c.chart).scalar_eq_sum (c.y.map_source hp) Initial.basis]
  simp only [scalar,trace,Harmonic.ExteriorChart.G,Initial.basis,Harmonic.gram_metricMatrix,
    Harmonic.metricMatrix_ricci D.metric c.chart (c.y.map_source hp)]
  simp [Sobolev.axis]

theorem patch (ho : IsOpen O) (hs : O ⊆ c.y.target)
    (he : EqOn h c.G O) (he' : EqOn k (-c.J D.k) O) : Patch O h k := by
  have hJ := Harmonic.ExteriorChart.Orders.second_smooth c (second_regular D c)
  refine ⟨ho,fun i j => RicciCoordinates.coord_regular ((c.smooth.mono hs).congr he) i j,
    fun i j => RicciCoordinates.coord_regular ((hJ.neg.mono hs).congr he') i j,?_,?_⟩
  · intro x hx
    rw [he hx]
    exact c.positive (hs hx)
  · intro x hx
    rw [he' hx,Pi.neg_apply]
    exact (second_symm D c (hs hx)).neg

end Curvature.Einstein.EndWaves.Constraints
