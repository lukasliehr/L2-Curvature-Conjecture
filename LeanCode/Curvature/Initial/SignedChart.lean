import Curvature.Initial.SignedChart.Differential
import Curvature.Initial.SeedChart

/-!
# Signed optical charts for the physical seed

For `st:fd089-2:seed`, retain a common diffeomorphism for the
Euclidean and physical bounds in both directions. The spatial
metric in the inverse bound is evaluated at the preimage.
-/

open Filter Metric Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SignedChart
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form)
open Optical (Dx PhaseSpace phaseMap)
open Optical.NormalData (Sign signed plus minus DifferentialBound ChartBounds)
open SelectedAngular (Seed globalSize)
open Bounds (Φ deviation)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "M" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
variable {u : Seed} {g : Field} {b : ℝ} (hs : ContMDiff M 𝓘(ℝ,ℝ) ∞ u)

open Continuity (length)

def MetricBounds (g : Field) (u : Seed) (K : ℝ) : Prop :=
  ∀ w : Sphere, ∃ e : Ambient ≃ₘ[ℝ] PhaseSpace w, ⇑e = phaseMap u w ∧
    DifferentialBound e K ∧ DifferentialBound e.symm K ∧
    (∀ x v, ‖fderiv ℝ e x v‖ ≤ K * length (g x) v) ∧
    ∀ y v, length (g (e.symm y)) (fderiv ℝ e.symm y v) ≤ K * ‖v‖

private theorem enlarge {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {r : ℝ}
    (hf : DifferentialBound f r) (hr : r ≤ 2) : DifferentialBound f 2 :=
  fun x => (hf x).trans hr

private theorem metric {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Ambient ≃ₘ[ℝ] V)
    (hg : ∀ x v : Ambient, (1/2:ℝ) * ‖v‖^2 ≤ form (g x) v v ∧
      form (g x) v v ≤ 2 * ‖v‖^2)
    (hf : DifferentialBound e (9/8)) (hr : DifferentialBound e.symm (8/7)) :
    (∀ x v, ‖fderiv ℝ e x v‖ ≤ 2 * length (g x) v) ∧
    ∀ y v, length (g (e.symm y)) (fderiv ℝ e.symm y v) ≤ 2 * ‖v‖ := by
  refine ⟨fun x v => ?_,fun y v => ?_⟩
  · have hh := ((fderiv ℝ e x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hf x) (norm_nonneg v))
    refine hh.trans (le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    rw [length,mul_pow,mul_pow,Real.sq_sqrt
      ((mul_nonneg (by norm_num) (sq_nonneg _)).trans (hg x v).1)]
    nlinarith only [(hg x v).1,sq_nonneg ‖v‖]
  · have hh := ((fderiv ℝ e.symm y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hr y) (norm_nonneg v))
    have ht := pow_le_pow_left₀ (norm_nonneg _) hh 2
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (norm_nonneg _),
      by nlinarith only [(hg (e.symm y) (fderiv ℝ e.symm y v)).2,ht,sq_nonneg ‖v‖]⟩

variable (hb : b ∈ Icc (0:ℝ) (1/8))
    (h : globalSize (deviation u) ≤ ENNReal.ofReal b)
    (hg : ∀ x v : Ambient, (1/2:ℝ) * ‖v‖^2 ≤ form (g x) v v ∧
      form (g x) v v ≤ 2 * ‖v‖^2)

include hs hb h

theorem gradient (σ : Sign) (w : Sphere) (x : Ambient) :
    ‖Dx (signed u σ) w x‖ ∈ Icc (3/4:ℝ) (5/4) :=
  slope hs hb σ w (SeedChart.chart hs hb h _) x

theorem charts (σ : Sign) : ChartBounds (signed u σ) 2 := by
  intro w
  have hc := SeedChart.chart hs hb h (argument σ w)
  exact ⟨_,diffeo_eq hs σ w hc,enlarge (forward hb σ w hc) (by norm_num),
    enlarge (reverse hb σ w hc) (by norm_num)⟩

include hg in
theorem metric_charts (σ : Sign) : MetricBounds g (signed u σ) 2 := by
  intro w
  have hc := SeedChart.chart hs hb h (argument σ w)
  let e := diffeo σ w hc
  have hf := forward hb σ w hc
  have hr := reverse hb σ w hc
  refine ⟨e,diffeo_eq hs σ w hc,enlarge hf (by norm_num),
    enlarge hr (by norm_num),metric e hg hf hr⟩

end Curvature.Initial.SignedChart
