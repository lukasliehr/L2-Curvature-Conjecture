import Curvature.Weighted.Basic
import Curvature.Geometry.RicciCoordinates.Metric
import Curvature.Calculus.MatrixBounds

/-!
# Filling a smooth Riemannian end by the Euclidean metric

For `st:mixed-coordinates:fill-def`, fix one radial cutoff for all
scales. The formula can use arbitrary values for the exterior metric
inside the missing ball. At those points the cutoff vanishes on an
open neighbourhood. All matrix norms are Frobenius norms.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Weighted.FilledMetric
open RicciCoordinates (Mat)

abbrev Field := X → Mat 3

def χ (x : X) : ℝ := 1 - θ x
def χR (R : ℝ) (x : X) : ℝ := χ (R⁻¹ • x)
def θR (R : ℝ) (x : X) : ℝ := 1 - χR R x

theorem radial {x y : X} (h : ‖x‖ = ‖y‖) : χ x = χ y := by
  have he := le_antisymm (unit_cutoff.2.2.2.1 y x h.ge) (unit_cutoff.2.2.2.1 x y h.le)
  exact congrArg (fun t => 1-t) he

theorem χ_smooth : ContDiff ℝ ∞ χ := contDiff_const.sub unit_cutoff.1

theorem χ_range (x : X) : χ x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (unit_cutoff.2.2.1 x).2,sub_le_self _ (unit_cutoff.2.2.1 x).1⟩

theorem χ_zero {x : X} (hx : ‖x‖ ≤ 1) : χ x = 0 := by
  rw [χ,unit_cutoff.2.2.2.2.1 x hx,sub_self]

theorem χ_one {x : X} (hx : 2 ≤ ‖x‖) : χ x = 1 := by
  rw [χ,unit_cutoff.2.2.2.2.2 x hx,sub_zero]

theorem θR_eq (R : ℝ) : θR R = truncation R := by
  funext x
  rw [θR,χR,χ,sub_sub_cancel]
  rfl

theorem χR_smooth (R : ℝ) : ContDiff ℝ ∞ (χR R) :=
  χ_smooth.comp (f := fun x : X => R⁻¹ • x) (by fun_prop)

def fill (G : Field) (R : ℝ) (x : X) : Mat 3 := 1 + χR R x • (G x - 1)
def a (G : Field) (R : ℝ) (x : X) := (fill G R x)⁻¹
def b (G : Field) (R : ℝ) (j : Fin 3) (x : X) : ℝ :=
  -(∑ i, ∑ l, a G R x i l * RicciCoordinates.Γ (fill G R) j i l x)

variable {G : Field} {R : ℝ} {x : X}

theorem inside (G : Field) (hR : 0 < R) (hx : ‖x‖ ≤ R) : fill G R x = 1 := by
  have he : χR R x = 0 := sub_eq_zero.mpr ((truncation_properties hR).2.2.2.1 x hx).symm
  rw [fill,he,zero_smul,add_zero]

theorem outside (G : Field) (hR : 0 < R) (hx : 2*R ≤ ‖x‖) : fill G R x = G x := by
  have he : χR R x = 1 := sub_eq_self.mpr ((truncation_properties hR).2.2.2.2 x hx)
  rw [fill,he,one_smul,add_sub_cancel]

theorem off_exterior (G : Field) (hR : 2 < R) (hx : x ∉ exterior 2) : fill G R x = 1 :=
  inside G (by linarith) ((le_of_not_gt hx).trans hR.le)

theorem on_exterior (G : Field) (hR : 0 < R) :
    EqOn (fill G R) G (exterior (2*R)) :=
  fun _ hx => outside G hR (le_of_lt hx)

theorem positive (hR : 2 < R) (hp : ∀ x ∈ exterior 2, (G x).PosDef) (x : X) :
    (fill G R x).PosDef := by
  by_cases hx : x ∈ exterior 2
  · rcases (χ_range (R⁻¹ • x)).1.eq_or_lt with hz|hz
    · change 0 = χR R x at hz
      rw [fill,← hz,zero_smul,add_zero]
      exact Matrix.PosDef.one
    have hc : 0 < χR R x := hz
    have hm : 0 ≤ 1 - χR R x := sub_nonneg.mpr (χ_range _).2
    have he : fill G R x = χR R x • G x + (1 - χR R x) • (1:Mat 3) := by
      rw [fill,smul_sub,sub_smul,one_smul]
      abel
    rw [he]
    exact ((hp x hx).smul hc).add_posSemidef (Matrix.PosSemidef.one.smul hm)
  rw [off_exterior G hR hx]
  exact Matrix.PosDef.one

theorem smooth (hR : 2 < R) (hG : ContDiffOn ℝ ∞ G (exterior 2)) :
    ContDiff ℝ ∞ (fill G R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ exterior 2
  · exact contDiffAt_const.add ((χR_smooth R).contDiffAt.smul
      ((hG.contDiffAt ((exterior 2).isOpen.mem_nhds hx)).sub contDiffAt_const))
  have hl : ‖x‖ ≤ 2 := le_of_not_gt hx
  refine (contDiffAt_const (c := (1:Mat 3))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (hl.trans_lt hR))] with y hy
  exact inside G (by linarith) (le_of_lt hy)

variable (hR : 2 < R) (hG : ContDiffOn ℝ ∞ G (exterior 2))
    (hp : ∀ x ∈ exterior 2, (G x).PosDef)
include hR hG hp

theorem metric : RicciCoordinates.Metric₂ (fill G R) univ :=
  ⟨isOpen_univ,(smooth hR hG).contDiffOn.of_le
    (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
    fun x _ => Matrix.isHermitian_iff_isSymm.mp (positive hR hp x).isHermitian,
    fun x _ => (positive hR hp x).det_pos.ne'⟩

theorem chart_metric : Chart.IsMetricOn (RicciCoordinates.field (fill G R)) univ :=
  RicciCoordinates.chart_metric (metric hR hG hp) (smooth hR hG).contDiffOn

theorem smooth_a : ContDiff ℝ ∞ (a G R) :=
  contDiffOn_univ.mp (MatrixBounds.smooth_inverse (smooth hR hG).contDiffOn
    (fun x _ => (positive hR hp x).det_pos.ne'))

theorem christoffel (j i l : Fin 3) (x : X) :
    RicciCoordinates.Γ (fill G R) j i l x =
      Chart.christoffel (RicciCoordinates.field (fill G R)) x
        (Sobolev.axis i) (Sobolev.axis l) j :=
  RicciCoordinates.Γ_chart (metric hR hG hp) (smooth hR hG).contDiffOn (mem_univ _) j i l

theorem smooth_b (j : Fin 3) : ContDiff ℝ ∞ (b G R j) := by
  have hc := (contDiffOn_univ.mp (chart_metric hR hG hp).smooth_christoffel)
  unfold b
  apply ContDiff.neg
  refine ContDiff.sum fun i _ => ContDiff.sum fun l _ => ?_
  have hΓ : ContDiff ℝ ∞ (RicciCoordinates.Γ (fill G R) j i l) := by
    rw [funext (christoffel hR hG hp j i l)]
    exact (EuclideanSpace.proj j : X →L[ℝ] ℝ).contDiff.comp
      ((hc.clm_apply contDiff_const).clm_apply contDiff_const)
  exact ((RicciCoordinates.coord i l).contDiff.comp (smooth_a hR hG hp)).mul hΓ

end Curvature.Weighted.FilledMetric
