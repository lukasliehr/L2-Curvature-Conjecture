import Curvature.ProductSlab.Completed.Restricted
import Curvature.Restart.Completed.Spaces.Path
import Curvature.Wave.Normal.Metric

/-!
# The metrics of the normal product as functions on `ℝ × ℝ³`

For `st:fm160-1:chart`. The metric `g(t)` and the lapse are written as functions of `(t,x)`, which
are constant in time outside `[0,S]`. On the closed strip of a window they are smooth, they agree
with the forms and the lapse of the window, and a cut gives the leaf metrics of the completed
energy spaces and the normal metric of the first order system.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Matrix Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form gram)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Restart.Completed (LeafMetrics axes axes_apply apply_eq_sum)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Tools

variable {S : ℝ} (W : Window S)

/-- A function which is a smooth scalar over a window is smooth on the closed strip. -/
theorem strip_smooth {F : ℝ × Space → ℝ} {f : W.J × Space → ℝ} (hf : SmoothScalar A f)
    (he : ∀ q : W.J × Space, F (incl q) = f q) : ContDiffOn ℝ ∞ F (Icc W.a W.b ×ˢ univ) := by
  refine (ext_smooth hf).smooth.congr fun z hz => ?_
  have hq : incl ((⟨z.1,hz.1⟩,z.2) : W.J × Space) = z := rfl
  rw [← hq,he,ext_incl]

/-- A matrix field with smooth entries is smooth. -/
theorem matrix_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {d : ℕ}
    {B : E → Matrix (Fin d) (Fin d) ℝ} (h : ∀ i j, ContDiffOn ℝ ∞ (fun p => B p i j) s) :
    ContDiffOn ℝ ∞ B s := by
  have he : B = fun p => ∑ i, ∑ j, B p i j • Matrix.single i j (1:ℝ) := by
    funext p
    conv_lhs => rw [Matrix.matrix_eq_sum_single (B p)]
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [he]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (h i j).smul contDiffOn_const

theorem gram_quadratic (B : Form Space) (v : Space) :
    v.ofLp ⬝ᵥ gram B (axes 3) *ᵥ v.ofLp = B v v := by
  have h : B v v = ∑ i, v i * B (Sobolev.axis i) v := by
    conv_lhs => rw [apply_eq_sum B v]
    simp only [sum_apply,smul_apply,smul_eq_mul]
  rw [h]
  simp only [dotProduct,Matrix.mulVec,Chart.gram_apply,axes_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (v i * ·) ?_
  rw [apply_eq_sum (B (Sobolev.axis i)) v]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Tools

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S) {lam K : ℝ}

/-- The nearest time in `[0,S]`. -/
def nearest (t : ℝ) : D.J := projIcc 0 S D.pos.le t

theorem nearest_of (r : W.J) : D.nearest r.val = D.time W r :=
  projIcc_of_mem D.pos.le (W.sub r.property)

/-- The metric `g(t)` as a field of forms on `ℝ³`, constant in time outside `[0,S]`. -/
def leaf (t : ℝ) (x : Space) : Form Space :=
  CoordinateDensity.form (d := 3) (D.g (D.nearest t)) x

/-- The lapse as a function on `ℝ × ℝ³`, constant in time outside `[0,S]`. -/
def lapseAt (z : ℝ × Space) : ℝ := lapse A D.G (cutClock D.J) (D.nearest z.1,z.2)

theorem leaf_eq (r : W.J) : D.leaf r.val = D.form W r := by
  funext x
  rw [leaf,D.nearest_of W r]
  rfl

theorem leaf_apply {t : ℝ} (ht : t ∈ Icc W.a W.b) : D.leaf t = D.form W ⟨t,ht⟩ :=
  D.leaf_eq W ⟨t,ht⟩

theorem lapseAt_eq (q : W.J × Space) : D.lapseAt (incl q) = D.n W q := by
  rw [D.n_into W q,lapseAt]
  exact congrArg (fun r => lapse A D.G (cutClock D.J) (r,q.2)) (D.nearest_of W q.1)

theorem lapseAt_apply {z : ℝ × Space} (hz : z.1 ∈ Icc W.a W.b) :
    D.lapseAt z = D.n W (⟨z.1,hz⟩,z.2) := D.lapseAt_eq W (⟨z.1,hz⟩,z.2)

theorem lapseAt_smooth : ContDiffOn ℝ ∞ D.lapseAt (Icc W.a W.b ×ˢ univ) :=
  strip_smooth W (D.n_smooth W) (D.lapseAt_eq W)

/-- The metrics of the leaves are jointly smooth on the closed strip. -/
theorem leaf_smooth :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => D.leaf z.1 z.2) (Icc W.a W.b ×ˢ univ) := by
  refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
  refine strip_smooth W (slice_pair_smooth (D.setting W).metric.toSmoothMetric v w) fun q => ?_
  have h : D.leaf (incl q).1 = D.form W q.1 := D.leaf_eq W q.1
  change D.leaf (incl q).1 q.2 v w = _
  rw [h,D.slice_metric W q.1]
  rfl

variable {D W}

/-- The leaves of a cut are leaf metrics of the completed energy spaces. -/
theorem Cut.leafMetrics (hc : D.Cut W lam K) : LeafMetrics D.leaf W.a W.b lam where
  lt := W.lt
  smooth := D.leaf_smooth W
  elliptic t ht x := by
    rw [D.leaf_apply W ht]
    exact hc.elliptic D W ⟨t,ht⟩ x

/-- Lapse and leaf metrics of a cut as the coefficients of the first order system. -/
def Cut.normal (hc : D.Cut W lam K) : Wave.Normal.NormalMetric W.a W.b lam where
  n := D.lapseAt
  g z := gram (D.leaf z.1 z.2) (axes 3)
  lt := W.lt
  one_le := hc.one_le_lam
  smooth_n := D.lapseAt_smooth W
  smooth_g := by
    refine matrix_smooth fun i j => ?_
    exact contDiffOn_clm_apply.mp (contDiffOn_clm_apply.mp (D.leaf_smooth W) _) _
  lapse {p} hp := by
    rw [D.lapseAt_apply W hp.1]
    exact hc.lapse _
  symm {p} hp := by
    ext i j
    rw [Matrix.transpose_apply,Chart.gram_apply,Chart.gram_apply,D.leaf_apply W hp.1]
    exact (D.form_positive W _ _).symm _ _
  bounds {p} hp v := by
    rw [gram_quadratic,D.leaf_apply W hp.1]
    exact hc.metric ⟨p.1,hp.1⟩ p.2 v

end Framed
end Curvature.ProductSlab
