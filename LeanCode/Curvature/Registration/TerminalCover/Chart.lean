import Curvature.Registration.FamilyParameters
import Curvature.Harmonic.SmallBalls
import Curvature.Geometry.BallVolume

/-!
# The chart hypotheses for a terminal cover

Lemma 125.12 (`st:fd188-1:cover`) uses only the metric and inclusion
properties of the chosen harmonic charts. All balls in the leaf are
taken for the original metric, including when the chart scale is a
quarter of the registration radius.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.TerminalCover

open Harmonic (X volumeMeasure)
open Atlas (coefficients)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {r : ℝ} {q : M} {χ : OpenPartialHomeomorph M X}

def patch (χ : OpenPartialHomeomorph M X) (u : ℝ) : Set M :=
  χ.source ∩ χ ⁻¹' ball 0 u

omit [ChartedSpace X M] [IsManifold I ∞ M] in
theorem patch_mono {u v : ℝ} (h : u ≤ v) : patch χ u ⊆ patch χ v :=
  fun _ hx => ⟨hx.1,ball_subset_ball h hx.2⟩

omit [ChartedSpace X M] [IsManifold I ∞ M] in
theorem patch_eq {u : ℝ} (h : ball (0:X) u ⊆ χ.target) :
    patch χ u = χ.symm '' ball (0:X) u := by
  ext x
  constructor
  · intro hx
    exact ⟨_,hx.2,χ.left_inv hx.1⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨χ.map_target (h hy),by rw [mem_preimage,χ.right_inv (h hy)]; exact hy⟩

structure Chart (hg : IsRiemannian I g) (q : M) (r : ℝ)
    (χ : OpenPartialHomeomorph M X) : Prop where
  chart : χ ∈ maximalAtlas I ∞ M
  center : q ∈ χ.source
  origin : χ q = 0
  target : closedBall (0:X) 40 ⊆ χ.target
  comparison : ∀ x ∈ ball (0:X) 40, ∀ v : X,
    (1/2) * ‖v‖^2 ≤ coefficients χ ((r^2)⁻¹ • g) x v v ∧
      coefficients χ ((r^2)⁻¹ • g) x v v ≤ 2 * ‖v‖^2
  balls : ∀ u ∈ Ioc (0:ℝ) 20,
    hg.spatialBall q (u*r/2) ⊆ patch χ u ∧ patch χ u ⊆ hg.spatialBall q (2*u*r)

namespace Chart

theorem of_small {k : BilinearField I M} {hr : 0 < r} {δ : ℝ}
    (h : Harmonic.SmallBalls.SmallChart hg k q hr δ 40 χ) (hδ : δ ≤ 1/2) :
    Chart hg q r χ := by
  refine ⟨h.chart,h.center,h.origin,h.target,?_,fun u hu => h.balls u (by norm_num; exact hu)⟩
  intro x hx v
  have hh := h.comparison x hx v
  rw [Harmonic.metric_quadratic] at hh
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 1/2 ≤ 1-δ) (sq_nonneg _)).trans hh.1,
    hh.2.trans (mul_le_mul_of_nonneg_right (by linarith : 1+δ ≤ 2) (sq_nonneg _))⟩

theorem length_bounds (h : Chart hg q r χ) (hr : 0 < r) {x : X} (hx : x ∈ ball (0:X) 20)
    (v : X) :
    (r/√2)^2 * ‖v‖^2 ≤ coefficients χ g x v v ∧
      coefficients χ g x v v ≤ (r*√2)^2 * ‖v‖^2 := by
  have he : coefficients χ ((r^2)⁻¹ • g) x v v = (r^2)⁻¹ * coefficients χ g x v v := rfl
  have hh := h.comparison x (ball_subset_ball (by norm_num : (20:ℝ) ≤ 40) hx) v
  rw [he,inv_mul_eq_div] at hh
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · linarith only [(le_div_iff₀ (by positivity : 0 < r^2)).mp hh.1]
  · linarith only [(div_le_iff₀ (by positivity : 0 < r^2)).mp hh.2]

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem volumes (h : Chart hg q r χ) (hr : 0 < r) {b : ℝ} (hb : 0 < b) (hu : b ≤ 9*r) :
    ENNReal.ofReal ((1/8)*(4*π/3)*b^3) ≤ volumeMeasure hg (hg.spatialBall q b) ∧
      volumeMeasure hg (hg.spatialBall q b) ≤ ENNReal.ofReal (8*(4*π/3)*b^3) := by
  have hm : 1 ≤ √(2:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hM : √(2:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hl : r/2 ≤ r/√2 := div_le_div_of_nonneg_left hr.le (by positivity) hM
  have hcmp : r/√2 ≤ r*√2 :=
    (div_le_self hr.le hm).trans (le_mul_of_one_le_right hr.le hm)
  have h₂ : (r*√2)/(r/√2) = 2 := by
    rw [div_div_eq_mul_div,mul_assoc,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  have h₁ : (r/√2)/(r*√2) = 1/2 := by rw [← inv_div,h₂,one_div]
  have hh := hg.centered_ball_volume h.chart h.center h.origin (by norm_num : (0:ℝ) < 20)
    ((closedBall_subset_closedBall (by norm_num : (20:ℝ) ≤ 40)).trans h.target)
    (by positivity : 0 < r/√2) hcmp (fun _ hx => h.length_bounds hr hx) hb (by linarith)
  rw [h₁,h₂] at hh
  norm_num only [show ((1:ℝ)/2)^3 = 1/8 by norm_num,show (2:ℝ)^3 = 8 by norm_num] at hh
  exact ⟨hh.1,hh.2.1⟩

end Chart
end Curvature.Registration.TerminalCover
