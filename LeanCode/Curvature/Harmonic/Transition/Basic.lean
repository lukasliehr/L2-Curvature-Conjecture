import Curvature.Harmonic.Realization.Basic
import Curvature.Harmonic.ChartBounds

/-!
# Domain and common tail of a transition map

For `st:fd019-2:atlas`, the overlap is determined by the two limit
charts. Both sample charts are taken at the same original index. Their
sources may vary with that index.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open FixedChart (MetricField)
open RicciCoordinates (part)
open Sobolev.Ball (region)

universe u v
local notation "I" => 𝓘(ℝ, X)

variable {A : Type v}

abbrev T (χ : A → OpenPartialHomeomorph X X) (a b : A) :=
  (χ a).trans (χ b).symm

abbrev D (χ : A → OpenPartialHomeomorph X X) (a b : A) := (T χ a b).source

/-- Scalar harmonic equation for each component on a coordinate patch. -/
def Equation (G : MetricField) (f : X → X) (x : X) : Prop :=
  ∀ k : Fin 3, (∑ i, ∑ j, (G x)⁻¹ i j * part i (part j (fun z => f z k)) x) = 0

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} (S : Samples hg p r₀ ε A)

def index (a b : A) (n : ℕ) := max (S.labels.start a) (S.labels.start b) + n

theorem start_left (a b : A) (n : ℕ) : S.labels.start a ≤ index S a b n :=
  (le_max_left _ _).trans (Nat.le_add_right _ _)

theorem start_right (a b : A) (n : ℕ) : S.labels.start b ≤ index S a b n :=
  (le_max_right _ _).trans (Nat.le_add_right _ _)

theorem index_tendsto (a b : A) : Tendsto (index S a b) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id

def pre (a b : A) (n : ℕ) : OpenPartialHomeomorph X X :=
  (S.chart a (index S a b n) (start_left S a b n)).symm.trans
    (S.chart b (index S a b n) (start_right S a b n))

def matrix (a b : A) (n : ℕ) : MetricField :=
  S.matrix a (index S a b n) (start_left S a b n)

variable {S} [∀ j, ConnectedSpace (M j)]

/-- The limit charts and their extended metrics. This record requires
no convergence of derivatives. -/
structure Charts (R : Realization S X) (χ : A → OpenPartialHomeomorph X X)
    (G : A → MetricField) : Prop where
  source : ∀ a, (χ a).source = ball 0 (2*(r₀/10))
  agree : ∀ a, EqOn (R.F a) (χ a) (ball 0 (2*(r₀/10)))
  smooth : ∀ a, ContDiffOn ℝ ∞ (χ a) (ball 0 (2*(r₀/10)))
  inverse : ∀ a, ContDiffOn ℝ ∞ (χ a).symm (χ a).target
  metric : ∀ a, ContDiffOn ℝ ∞ (G a) (ball 0 (4*(r₀/10)))
  comparable : ∀ a, RicciCoordinates.Comparable (region 0 (4*(r₀/10))) (Real.exp ε) (G a)
  gauge : ∀ a, ∀ x ∈ ball 0 (4*(r₀/10)), ∀ k, RicciCoordinates.gauge (G a) k x = 0
  pullback : ∀ a, ∀ x ∈ ball 0 (2*(r₀/10)), ∀ v w : X,
    ⟪fderiv ℝ (χ a) x v, fderiv ℝ (χ a) x w⟫ = RicciCoordinates.field (G a) x v w

end Curvature.Harmonic.Transition
