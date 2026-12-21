import Curvature.Initial.ForcedStrip.Norms.Basic
import Curvature.Initial.ForcedStrip.Phase.Image

/-!
# Spectral and area comparisons in the graph chart

For (S4) of `st:initial-angular:setting`, retain the two-sided
constant, the sharper lower bound and both inverse eigenvalues.
The coordinate density is smooth and strictly positive.
-/

open Filter MeasureTheory Matrix Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane slope form_dot)
open Continuity (times)
open RicciCoordinates (Mat form)
variable {CL ε s : ℝ} {g k : Field} {F : Phase} {w : Sphere}
set_option maxHeartbeats 450000

def c (CL ε : ℝ) := EntireGraph.M (CL*ε)

theorem c_one (CL ε : ℝ) : 1 ≤ c CL ε := by
  unfold c EntireGraph.M
  nlinarith [sq_nonneg (CL*ε)]

theorem c_pos (CL ε : ℝ) : 0 < c CL ε := zero_lt_one.trans_le (c_one _ _)

theorem inv_c (CL ε : ℝ) : (c CL ε)⁻¹ ≤ 1/2 := by
  rw [one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (show (2:ℝ) ≤ c CL ε by unfold c EntireGraph.M; nlinarith [sq_nonneg (CL*ε)])
    |> fun h => by simpa only [one_div] using h

theorem chart_slope (hs : s ∈ times 2) (hb : ∀ y, ‖slope (F.f w) (s,y)‖ ≤ CL*ε) (y) :
    ‖fderiv ℝ (fun z => F.f w (s,z)) y‖ ≤ CL*ε := by
  rw [← EntireGraph.norm_gradient,← F.slope_eq w hs]
  exact hb y

theorem metric_bounds (h : S1 CL ε g k) (hs : s ∈ times 2)
    (hb : ∀ y, ‖slope (F.f w) (s,y)‖ ≤ CL*ε) (y v : Plane) :
    (1/2:ℝ) * ‖v‖^2 ≤ form (F.gamma g w s y) v v ∧
      form (F.gamma g w s y) v v ≤ c CL ε * ‖v‖^2 :=
  EntireGraph.induced_bounds (F.orthogonal w) h.elliptic (chart_slope hs hb) y v

theorem spectral (h : S1 CL ε g k) (hs : s ∈ times 2)
    (hb : ∀ y, ‖slope (F.f w) (s,y)‖ ≤ CL*ε) (y : Plane) :
    let G := F.gamma g w s y
    let C := c CL ε
    (∃ (e : OrthonormalBasis (Fin 2) ℝ Plane) (a : Fin 2 → ℝ),
      (∀ i, a i ∈ Icc C⁻¹ C ∧ (a i)⁻¹ ∈ Icc C⁻¹ C) ∧
      (∀ i, G *ᵥ (e i).ofLp = a i • (e i).ofLp) ∧ G.det = ∏ i, a i ∧
      ∀ i, G⁻¹ *ᵥ (e i).ofLp = (a i)⁻¹ • (e i).ofLp) ∧
    F.rho g w s y ∈ Icc C⁻¹ C := by
  intro G C
  have hp := EntireGraph.induced_pos (F.orthogonal w) h.data.positive
    (fun z => F.f w (s,z)) y
  have hc : 0 < C := c_pos _ _
  have hl : C⁻¹ ≤ C := (inv_le_one_of_one_le₀ (c_one _ _)).trans (c_one _ _)
  have he (v : Plane) : C⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ C * ‖v‖^2 := by
    rw [← form_dot]
    exact ⟨(mul_le_mul_of_nonneg_right (inv_c CL ε) (sq_nonneg _)).trans
      (metric_bounds h hs hb y v).1,(metric_bounds h hs hb y v).2⟩
  obtain ⟨⟨e,a,ha,ha',hd,hi⟩,hdet,_⟩ := positive_matrix_bounds
    (isHermitian_iff_isSymm.mp hp.isHermitian) (inv_pos.mpr hc) hl he
  refine ⟨⟨e,a,fun i => ⟨ha i,?_,?_⟩,ha',hd,hi⟩,?_,?_⟩
  · exact one_div_le_one_div_of_le ((inv_pos.mpr hc).trans_le (ha i).1) (ha i).2
      |> fun hh => by simpa only [one_div] using hh
  · simpa only [inv_inv] using (inv_anti₀ (inv_pos.mpr hc) (ha i).1)
  · exact Real.le_sqrt_of_sq_le hdet.1
  · exact Real.sqrt_le_iff.mpr ⟨hc.le,hdet.2⟩

theorem density_smooth (h : S1 CL ε g k) (F : Phase) (w : Sphere) (hs : s ∈ times 2) :
    ContDiff ℝ (∞:ℕ∞ω) (F.rho g w s) ∧ ∀ y, 0 < F.rho g w s y := by
  have hG (i j : Fin 2) : ContDiff ℝ (∞:ℕ∞ω) (fun y => F.gamma g w s y i j) := by
    have hc := contDiffOn_univ.mp
      (EntireGraph.induced_regular (F.slice w hs) h.data.metric (F.Q w))
    simp_rw [← RicciCoordinates.form_axis]
    exact (hc.clm_apply contDiff_const).clm_apply contDiff_const
  have hp (y) : 0 < (F.gamma g w s y).det :=
    (EntireGraph.induced_pos (F.orthogonal w) h.data.positive _ _).det_pos
  refine ⟨ContDiff.sqrt ?_ (fun y => (hp y).ne'),fun y => Real.sqrt_pos.mpr (hp y)⟩
  simp only [Matrix.det_fin_two]
  exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))

theorem area_bounds (h : S1 CL ε g k) (hs : s ∈ times 2)
    (hb : ∀ y, ‖slope (F.f w) (s,y)‖ ≤ CL*ε) :
    ENNReal.ofReal ((c CL ε)⁻¹) • (volume : Measure Plane) ≤ F.chartArea g w s ∧
    F.chartArea g w s ≤ ENNReal.ofReal (c CL ε) • (volume : Measure Plane) := by
  rw [← withDensity_const,← withDensity_const]
  exact ⟨withDensity_mono (.of_forall fun y => ENNReal.ofReal_le_ofReal (spectral h hs hb y).2.1),
    withDensity_mono (.of_forall fun y => ENNReal.ofReal_le_ofReal (spectral h hs hb y).2.2)⟩

end Curvature.Initial.ForcedStrip.Norms
