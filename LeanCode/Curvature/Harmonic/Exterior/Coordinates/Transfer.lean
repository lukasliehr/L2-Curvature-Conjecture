import Curvature.Harmonic.Exterior.Coordinates.Correction
import Curvature.Harmonic.Exterior.Coordinates.Domain
import Curvature.Harmonic.Buffered.Coordinates
import Curvature.Harmonic.Exterior.Basic
import Curvature.Green.Laplacian.Hessian

/-!
# The corrected end chart and its two covariant fields

In `st:a3-harmonic-end:coordinates` restrict the filled fields to the
source of the Euclidean change of variables. Their values there are
the original ones. Hence their images are the geometric components
in the composed chart, with the two different exterior weights.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorCoordinates

open Weighted (MemWeighted Region exterior weight vol)
open Weighted.TensorChange (Comparable)
open Weighted.ExteriorCutoff (cut)
open Weighted.FilledMetric (fill)
open MetricChange (jac)
open Extension.Ball.Density (D₁)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} {L : ℝ} {v : X → X} {χ : OpenPartialHomeomorph X X}

private theorem restrict_mem {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : X → E} (Ω : Region) (hf : MemLp f p) : MemLp f p (vol Ω) :=
  hf.mono_measure Measure.restrict_le_self

namespace Change

variable (h : Change L v χ) (c : EndChart M)
    (hc : Correction (metricMatrix c.chart g) L v)

include h hc

theorem harmonic (hg : IsRiemannian I g) : HarmonicCoordinates hg (c.chart.trans χ) := by
  intro i p hp
  have he : (fun q => c.chart.trans χ q i) ∘ c.chart.symm =ᶠ[𝓝 (c.chart p)]
      (fun z => z i + v z i) :=
    (h.transition c hp.2).mono fun _ hz => congrArg (fun w : X => w i) hz
  rw [← laplace_chart hg c.atlas hp.1 (c.chart.trans χ).open_source
    (coordinate_smooth (h.chart_atlas c) i) hp,laplace_local he]
  exact hc.exterior_equation i (h.outside hp.2)

theorem transfer (hk : Atlas.SmoothEntries Initial.basis k)
    (hm : MemWeighted (exterior 1) 1 (-3/2) (c.array k)) :
    let y := c.chart.trans χ
    let V := exterior (3*L)
    (∀ x ∈ V, Comparable (metricMatrix y g x) (8/25) (8/3)) ∧
      MemWeighted V 2 (-1/2) (metricMatrix y g - 1) ∧
      MemWeighted V 1 (-3/2) (metricMatrix y k) := by
  intro y V
  let Ω : Region := ⟨χ.source,χ.open_source⟩
  let G := metricMatrix c.chart g
  let K := metricMatrix c.chart k
  have hK : ContDiffOn ℝ ∞ K (exterior 1) := by
    rw [← c.target]
    exact Buffered.smooth_k c.atlas hk
  obtain ⟨hs,he,hk₁,hk₃⟩ :=
    second_fill (by linarith [h.large] : 1 < L) hK (second_mem c k hm)
  have hg₃ := (first_bounds (f := fill G L - 1) (hc.regular.sub contDiff_const) hc.weighted).1
  rw [Finish.D₁_sub_one] at hg₃
  have hu : ContDiff ℝ ∞ (jac v) :=
    contDiffOn_univ.mp (MetricChange.smooth_jac isOpen_univ h.smooth.contDiffOn)
  obtain ⟨hu₀,hu₁,hu₂⟩ := second_bounds hu hc.derivative
  obtain ⟨hu₃,hu₆⟩ := first_bounds hu hc.derivative
  refine Weighted.TensorWeights.tensor_weights (Ω := Ω) (G := fill G L) (K := cut L K)
    (J₀ := (1+1/2)^3) (W₀ := 2) χ rfl h.target h.agree h.inverse
    h.smooth.contDiffOn (fun x _ => hc.small x) (by norm_num) (by norm_num)
    (fun x _ => h.determinant x) (fun x _ => h.weights x)
    hc.regular.contDiffOn hs.contDiffOn
    (fun x _ => Matrix.isHermitian_iff_isSymm.mp (hc.positive x).isHermitian)
    (fun x _ => hc.bounds x) ?_ ?_ (hc.weighted.restrict le_top) (hk₁.restrict le_top)
    (restrict_mem Ω hg₃) (restrict_mem Ω hk₃)
    (restrict_mem Ω hu₀) (restrict_mem Ω hu₁) (restrict_mem Ω hu₂)
    (restrict_mem Ω hu₃) (restrict_mem Ω hu₆)
  · intro x hx
    rw [Weighted.FilledMetric.on_exterior G (by linarith [h.large] : 0 < L) (h.outside hx)]
    exact h.matrix c g hx
  · intro x hx
    rw [he (h.outside hx)]
    exact h.matrix c k hx

end Change

omit [IsManifold I ∞ M] in
theorem comparison {y : OpenPartialHomeomorph M X}
    (ht : y.target = (exterior L : Set X))
    (he : ∀ x ∈ exterior L, Comparable (metricMatrix y g x) (8/25) (8/3)) :
    Comparison g y (25/8) := by
  intro x hx u
  rw [← metric_quadratic,show ((25/8:ℝ))⁻¹ = 8/25 by norm_num]
  obtain ⟨hl,hu⟩ := he x (ht.le hx) u
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩

/-- The harmonicity field of an exterior chart gives the metric trace
of the covariant Hessian, in the actual chart of the end. -/
theorem hessian_zero {hg : IsRiemannian I g} {r Λ : ℝ}
    (y : ExteriorChart hg r Λ) (a : Fin 3) {p : M} (hp : p ∈ y.y.source) :
    (∑ i, ∑ j, (y.G (y.y p))⁻¹ i j *
      Tensor.inChart Initial.basis y.y
        (Tensor.hessian Initial.basis hg.toSmoothMetric (fun z => y.y z a))
        Fin.elim0 ![i,j] (y.y p)) = 0 := by
  rw [ExteriorChart.G,← gram_metricMatrix,← Green.trace_hessian hg Initial.basis
    y.chart hp y.y.open_source (coordinate_smooth y.chart a) hp]
  exact y.harmonic a p hp

end Curvature.Harmonic.ExteriorCoordinates
