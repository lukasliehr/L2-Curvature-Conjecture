import Curvature.Registration.Crossing.Compare.Coordinates
import Curvature.Registration.Crossing.Metrics

/-!
# Gauge comparison on the common physical cap

Apply the local vacuum comparison at the original radius and clock,
with the causal speed from the branch. The strict comparison speed
is the slope of that same family of balls.

See `sc:registration:crossing-cap`.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.L2Operator Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf Model)
open Sobolev (axis)
open Einstein (spacetime spacePart)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {p a : M} {Γ C : ℝ} {V : Set Einstein.X}

namespace Crossing

local notation "A" => 𝓘(ℝ,Model)
variable {b T Cb : ℝ} {R : ℝ → ℝ} {ψ : Model → M} {ψb : X → M}
    {W : Set M} {e : OpenPartialHomeomorph M Model} {y : Einstein.X}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {F : ℝ × N → M} {t₀ : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F t₀ T γ)

include h in
theorem compare (Hc : CommonInverse I t Y U₁ b T R ψ ψb W e)
    (hVac : h.Vacuum) (hG : Chart.IsMetricOn G V) (hV : U₁ ⊆ V)
    (hVacG : ∀ y ∈ V, y 0 < 0 → Chart.ricci G y = 0)
    (haxis : FutureAxis G N₀ U₁) (hY : ContMDiff I B ∞ Y)
    (hR : Continuous R) (hmono : StrictMono R) (hr : 0 < R b) (hC : 0 < C) (hCD : C < Cb)
    (hi : ∀ z ∈ graphDomain b T R, ∀ v w, g (ψ z) v w =
      G (Y (ψ z)) (mvfderiv I Y (ψ z) v) (mvfderiv I Y (ψ z) w))
    (hcap : ∀ x ∈ Metric.closedBall (0:X) (R b), ClosedData I g t Y L G N₀ U₁ Q Γ C (ψb x)) :
    ∃ (D : Gauge.Map) (δ : ℝ), Gauge.Comparison (O e) b (R b) (g₁ I g e) (g₂ Y G e) Cb D δ := by
  obtain ⟨hd,hd',he,hj⟩ := both_metrics Hc h.space.slab.metric.toSmoothMetric h.space.atlas
    hVac hG hV hVacG hR hmono hi
  exact compare_of_metrics h Hc hY haxis hcap hr hC hCD hd hd' he hj

end Crossing
end Curvature.Registration
