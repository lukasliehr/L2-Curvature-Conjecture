import Curvature.Harmonic.Transition.Difference
import Curvature.Harmonic.Transition.Scalar
import Curvature.Harmonic.Transition.Inverse
import Curvature.Harmonic.Approximation.Sum
import Curvature.Harmonic.LimitCutoffs.Patches
import Curvature.Harmonic.MetricLimits

/-!
# Transition convergence after Euclidean identification

Part 3, `st:fd019-2:atlas`. The two charts agree on their overlap only
in the limit. The prelimit maps are evaluated on a common tail. All
coefficient bounds use the original chart order and the full ordered
Hessian of the metric difference.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition
open FixedChart (MetricField)
open Sobolev.Ball (region)
open Extension.Ball.Density
open RicciCoordinates (Comparable)

universe u v
local notation "I" => 𝓘(ℝ, X)
variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v} {S : Samples hg p r₀ ε A}
    {R : Realization S X} {χ : A → OpenPartialHomeomorph X X} {G : A → MetricField}

/-- The convergence assumption at the one radius used for coefficients. -/
def MetricLimitAtThree (S : Samples hg p r₀ ε A) (a : A) (g : MetricField) : Prop :=
  TendstoUniformlyOn (S.matrixTail a) g atTop (ball 0 (3*(r₀/10))) ∧
  Tendsto (fun n => let f := S.matrixTail a n - g
    orderedSize (region 0 (3*(r₀/10))) 2 2 f (D₁ f) (D₂ f)) atTop (𝓝 0)

omit [∀ j, ConnectedSpace (M j)] in
theorem at_three {a : A} (h : S.MetricLimit a (G a)) : MetricLimitAtThree S a (G a) := by
  have hr := S.positive
  exact ⟨h.uniform _ (by positivity) (by linarith),h.sum _ (by positivity) (by linarith)⟩

namespace Charts
variable (h : Charts R χ G)
include h

theorem coefficients {a : A} (b : A) (ht : MetricLimitAtThree S a (G a)) :
    InverseConvergence (D χ a b) (fun n x => (matrix S a b n x)⁻¹) (fun x => (G a x)⁻¹) := by
  have hr := S.positive
  have hs : region 0 (3*(r₀/10)) ≤ region 0 (4*(r₀/10)) := ball_subset_ball (by linarith)
  have hp (n) := S.matrix_properties a _ (Nat.le_add_right (S.labels.start a) n)
  have hi := inverse_convergence (s := r₀/10) (g := S.matrixTail a) (by positivity)
    (fun n => (hp n).1.mono hs) ((h.metric a).mono hs)
    (fun n => (hp n).2.1.restrict hs) ((h.comparable a).restrict hs) ht.1 ht.2
  let σ n := index S a b n - S.labels.start a
  have hσ : StrictMono σ := by
    intro i j hij
    unfold σ index
    omega
  have he : matrix S a b = S.matrixTail a ∘ σ := by
    funext n
    have hh : S.labels.start a + σ n = index S a b n := Nat.add_sub_of_le (start_left S a b n)
    simp only [Function.comp_apply, Samples.matrixTail, matrix]
    congr 1
    exact hh.symm
  rw [he]
  exact (hi.subseq hσ).mono (T χ a b).open_source (h.domain a b)

variable [∀ j, T2Space (M j)]

/-- One compactly contained open set, including the empty set. -/
theorem mixed {a : A} (b : A) (ht : MetricLimitAtThree S a (G a))
    {O : Set X} (ho : IsOpen O) (hs : closure O ⊆ D χ a b) :
    Mixed O (fun n => ⇑(pre S a b n)) (T χ a b) := by
  have hk := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (hs.trans ((h.domain a b).trans ball_subset_closedBall))
  have hO := subset_closure.trans hs
  have hw : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (pre S a b n) O := by
    filter_upwards [h.eventually a b] with n hn using hn.2.2.1.mono hO
  have ha (n : ℕ) (x : X) (hx : x ∈ D χ a b) : ‖(matrix S a b n x)⁻¹ - 1‖ ≤ 1/2 := by
    have h₀ := S.positive
    have hy := ball_subset_ball (by linarith : 2*(r₀/10) ≤ 4*(r₀/10)) (h.domain a b hx)
    exact FixedChart.inverse_small (S.matrix_properties a _ (start_left S a b n)).2.1
      S.tolerance.1 (by linarith [S.tolerance.2]) hy
  refine Mixed.of_coordinates ho hw ((h.limit a b).2.1.mono hO) (fun i => ?_)
  exact scalar_mixed (f := fun n x => pre S a b n x i) (h.coefficients b ht) ha
    (h.limit_component a b i) (h.difference_uniform a b i) (h.difference_eventually a b i) hk hs

/-- All pairs use the same domains and the same original sample sequence. -/
theorem atlas (ht : ∀ a, MetricLimitAtThree S a (G a)) (a b : A) :
    (∀ᶠ n in atTop, D χ a b ⊆ (pre S a b n).source ∧
      MapsTo (pre S a b n) (D χ a b) (ball 0 (3*(r₀/10))) ∧
      ContDiffOn ℝ ∞ (pre S a b n) (D χ a b)) ∧
    LimitCutoffs.Transitions S χ a b := by
  refine ⟨(h.eventually a b).mono fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1⟩,fun O ho hs => ?_⟩
  exact ⟨h.mixed b (ht a) ho hs,(h.eventually a b).mono fun _ hn => hs.trans hn.1⟩

end Charts
end Curvature.Harmonic.Transition
