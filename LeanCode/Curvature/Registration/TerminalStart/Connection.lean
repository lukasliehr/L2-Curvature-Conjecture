import Curvature.Registration.TerminalStart.Extension

/-!
# Comparing the covariant derivatives of the two normals

For the second fundamental form in st:fd034-2:terminal-start
pull back the smooth extension metric on the whole coordinate side.
Unique differentiability of the extended chart target at a face
computes its connection in every tangent direction there.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A₄" => 𝓘(ℝ,Model)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace MatchedData

variable (L : d.Extension) {y : M'} {z : Target}

theorem reference_nonpositive (hs : p.σ = -1) (hz : z ∈ d.reference.y.target) : z 0 ≤ 0 := by
  obtain ⟨U,_,hu⟩ := d.reference.target_relative
  rw [hu,p.side_terminal hs] at hz
  exact hz.2

theorem model_agrees (hs : p.σ = -1) :
    EqOn (d.model L).G d.reference.G ((d.model L).V ∩ d.reference.y.target) := by
  rw [model,L.reference_target]
  exact fun _ hz => L.reference_past _ ⟨hz.1,d.reference_nonpositive hs hz.2⟩

theorem model_connection (hs : p.σ = -1) (hy : y ∈ d.reference.y.source)
    (hz : d.reference.y.toFun y ∈ L.V) (u : TangentSpace I' y) :
    mvfderiv I' d.reference.y.toFun y
        (d.reference.metric.toSmoothMetric.vectorDerivative (normal I' g' τ) y u) =
      fderiv ℝ (d.model L).ν (d.reference.y.toFun y) (mvfderiv I' d.reference.y.toFun y u) +
        Chart.christoffel (d.model L).G (d.reference.y.toFun y)
          (mvfderiv I' d.reference.y.toFun y u) ((d.model L).ν (d.reference.y.toFun y)) := by
  let R := d.model L
  let X := normal I' g' τ
  let C := extChartAt I' y
  have hX : SmoothField I' X :=
    d.reference.metric.toSmoothMetric.smooth_normal d.reference.clock d.reference.timelike
  obtain ⟨U,B⟩ := d.reference.metric.toSmoothMetric.representative_spec y
  obtain ⟨Y,W,H⟩ := hX y y B.source
  obtain ⟨f,D,hm,hD,P,hf⟩ := d.reference.coord_pullback R.isMetricOn (d.model_agrees L hs)
    hy (d.model_domain L hz) (B.restrict H.isOpen H.mem)
  have he (z) (hw : z ∈ C.target ∩ D) : fderiv ℝ f z (Y z) = R.ν (f z) := by
    obtain ⟨a,ha,rfl⟩ := C.surjOn hw.1
    obtain ⟨h₁,h₂,h₃⟩ := hf _ ha hw.2
    have hg : d.reference.y.toFun a ∈ R.V := h₂ ▸ P.mapsTo hw
    rw [show R.V = (L.V : Set Target) from L.reference_target _] at hg
    rw [H.eval ha (hD hw.2).2,h₂,h₃]
    exact d.model_normal L h₁ hg (d.reference_nonpositive hs (d.reference.y.map_source' h₁))
  have hY := (H.smooth.contDiffAt (H.isOpen.mem_nhds H.mem)).differentiableAt (by simp)
  have hν := (R.ν_smooth.contDiffAt (R.V_open.mem_nhds (P.mapsTo hm))).differentiableAt (by simp)
  have H' := P.direction_map he hm hY hν (chartD I' y y u)
  obtain ⟨_,h₂,h₃⟩ := hf y B.source hm.2
  rw [h₂,h₃] at H'
  rw [← h₃,d.reference.metric.toSmoothMetric.vectorDerivative_eval d.reference.atlas hX B H]
  exact H'

theorem model_second (hs : p.σ = -1) (hy : y ∈ d.reference.y.source)
    (hz : d.reference.y.toFun y ∈ L.V) (u v : TangentSpace I' y) :
    (d.model L).K (d.reference.y.toFun y) (mvfderiv I' d.reference.y.toFun y u)
        (mvfderiv I' d.reference.y.toFun y v) =
      d.reference.metric.toSmoothMetric.secondForm τ y u v := by
  rw [(d.model L).K_apply (d.model_domain L hz),← d.model_connection L hs hy hz,
    d.model_metric L hy hz (d.reference_nonpositive hs (d.reference.y.map_source' hy))]
  rfl

end MatchedData
end Curvature.Registration
