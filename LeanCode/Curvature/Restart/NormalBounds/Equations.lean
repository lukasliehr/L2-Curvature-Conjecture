import Curvature.Restart.NormalBounds.Equations.Time

/-!
# Geometry and equations for the initial normal labels

Step 1 of `st:fd204-2:normal-bounds`. The time-dependent arrays
are those of the original normal product in the original end
coordinates. Supply only the two bounds from the later quantitative
estimates. The terminal extension, when present, is on the same
coordinate arrays.
-/

open Set Filter IsManifold Manifold Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Development
open Harmonic (X metricMatrix)
open Temporal (Leaf)
open ClassicalLapse (EndData)
open Weighted (exterior)
open Restart.Exterior (Joint Evolution Terminal Slice kNormSq kSquare nHess)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth) (H : EndData D)
    {b Λ A : ℝ}


open EndEquations (sub)
open Restart (lp)
open RicciCoordinates (Γ part)

theorem end_comparable {r : ℝ} (hr : r ∈ J.carrier)
    (hΛ : Green.Comparison (d.product.metric r) H.Φ H.Φ.source Λ) :
    RicciCoordinates.Comparable (exterior (2*H.R)) Λ (d.endG H r) := by
  let s : J := ⟨r,hr⟩
  have hm := d.product.riemannian d.space s
  refine ⟨hΛ.one,(Harmonic.smooth_metricMatrix hm H.atlas).continuousOn.mono (sub H),
    fun _ hx => (Harmonic.coordinate_metric hm H.atlas).symm (sub H hx),?_⟩
  intro x hx v
  have hb := hΛ.bound
  rw [H.Φ.image_source_eq_target] at hb
  rw [endG,Harmonic.metric_quadratic]
  exact hb x (sub H hx) v

include hd in
theorem end_slice {r : ℝ} (hr : r ∈ J.carrier)
    (hΛ : Green.Comparison (d.product.metric r) H.Φ H.Φ.source Λ) (hA : 1 ≤ A)
    (hsize : let w := Restart.Exterior.u (d.endG H r) (d.endK H r) + Restart.Exterior.v (d.endN H r)
             lp (exterior (2*H.R)) w 2 + lp (exterior (2*H.R)) w ⊤ ≤ ENNReal.ofReal A) :
    Slice (2*H.R) Λ A (d.endG H r) (d.endK H r) (d.endN H r) := by
  letI : NoncompactSpace D.M := H.noncompact
  let s : J := ⟨r,hr⟩
  exact ⟨by linarith [H.radius],d.end_comparable H hr hΛ,hA,
    (Harmonic.smooth_metricMatrix (d.product.riemannian d.space s) H.atlas).mono (sub H),
    (Harmonic.Buffered.smooth_k H.atlas (d.labelledDatum s).regular).mono (sub H),
    (d.product.lapse_smooth d.space H.atlas r hr).mono (sub H),
    fun _ hx => WaveAtlas.second_symmetric (d.labelledDatum s) H.atlas (sub H hx),
    fun x _ => d.labelRange hd s (H.Φ.symm x),
    fun _ hx => EndEquations.lapse_equation d H s (sub H hx),hsize⟩

include hd in
theorem end_evolution (hb : 0 < b) (hJ : Ico 0 b ⊆ J.carrier)
    (hΛ : ∀ r ∈ Ico 0 b, Green.Comparison (d.product.metric r) H.Φ H.Φ.source Λ)
    (hA : 1 ≤ A)
    (hsize : ∀ r ∈ Ico 0 b,
      let w := Restart.Exterior.u (d.endG H r) (d.endK H r) + Restart.Exterior.v (d.endN H r)
      lp (exterior (2*H.R)) w 2 + lp (exterior (2*H.R)) w ⊤ ≤ ENNReal.ofReal A) :
    Evolution (2*H.R) Λ A b (d.endG H) (d.endK H) (d.endN H) := by
  obtain ⟨hg,hk,hn⟩ := d.end_joint hd H hJ
  exact ⟨hb,fun r hr => d.end_slice hd H (hJ hr) (hΛ r hr) hA (hsize r hr),hg,hk,hn,
    fun _ hr _ hx => EndEquations.metric_time d H hJ hr (sub H hx),
    fun _ hr _ hx => EndEquations.second_time d H hJ hr (sub H hx),
    fun r hr _ hx => EndEquations.momentum d H ⟨r,hJ hr⟩ (sub H hx)⟩

end Curvature.Development
