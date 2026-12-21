import Curvature.Restart.NormalBounds.Cover
import Curvature.Restart.NormalBounds.Prefix
import Curvature.Restart.NormalBounds.Equations
import Curvature.Restart.NormalBounds.Dilation
import Curvature.Restart.NormalBounds.Restriction

/-!
# Uniform estimates before the terminal time

All constants are functions of the initial chart system, an upper
bound for the terminal time and the given uniform intrinsic bounds.
No assumption at the terminal time appears in these estimates.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Development
open Harmonic (X metricMatrix volumeMeasure)
open Temporal (Leaf)
open ClassicalLapse (Ω Atlas Family EndData InitialCharts arrayConstant tensorSize)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index exterior)
open Sobolev (classicalGradient)
open Restart.NormalBounds (ChartBound U)

local notation "S" => 𝓘(ℝ,X)
universe u
variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth) {H : EndData D} (C : InitialCharts H)
    {b b' κ r : ℝ} {A : ℕ → ℝ}
    (hb : 0 < b) (hJ : Ico 0 b ⊆ J.carrier) (hbb : b ≤ b')
    (hκ : 0 ≤ κ) (hA : ∀ j, 0 ≤ A j)
    (hk : ∀ s : J, s.val < b → tensorSize (d.product.riemannian d.space s) ⊤
      (Tensor.ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.labelledDatum s).P j ≤ ENNReal.ofReal (A j))

open Restart.NormalBounds (L Λ tail M_one smaller spatialCost)
open ClassicalLapse (chartArray)

include hd C hb hJ hbb hκ hA hk hp

theorem normal_evolution :
    Restart.Exterior.Evolution (2*H.R) (Λ H b' κ) (Restart.NormalBounds.M C b' κ A)
      b (d.endG H) (d.endK H) (d.endN H) ∧
    ∀ r ∈ Ico 0 b, Restart.lp (exterior (2*H.R)) (Restart.D 1 (d.endK H r)) 2 ≤
      ENNReal.ofReal (U C b' κ A 1) := by
  have he (r) (hr : r ∈ Ico 0 b) := (d.normal_chart hd C hb hJ hbb hκ hA hk hp hr).1
  refine ⟨d.end_evolution hd H hb hJ
    (fun r hr => d.end_comparison_of_le hd H hb hJ hκ hk hr.1 hr.2 hbb)
    (M_one C b' κ A) (fun r hr => (he r hr).size_dilate C),
    fun r hr => (he r hr).dk_dilate C⟩

theorem normal_cover (hr : r ∈ Ico 0 b) (i : Fin (C.N+1)) :
    Green.Comparison (d.product.metric r) (smaller C.A i) (smaller C.A i).source (L C b' κ) ∧
    ∀ m, ∀ x ∈ (smaller C.A i).target,
      ‖Restart.D m (chartArray (smaller C.A i) (d.product.metric r)) x‖ ≤
        spatialCost (L C b' κ) (U C b' κ A) m ∧
      ‖Restart.D m (chartArray (smaller C.A i) (d.product.second d.space r)) x‖ ≤
        3^((m:ℝ)/2) * arrayConstant * U C b' κ A (m+2) := by
  obtain ⟨hs,he⟩ := d.normal_chart hd C hb hJ hbb hκ hA hk hp hr
  refine ⟨Restart.NormalBounds.smaller_comparison C.A (he i),fun m x hx => ?_⟩
  have hy : x ∈ Ω i := (Restart.NormalBounds.smaller_target C.A i).le hx
  exact ⟨hs.metric_order (d.product.riemannian d.space ⟨r,hJ hr⟩) (he i) m hy,
    hs.second_order m hy⟩

theorem normal_ordinary (hr : r ∈ Ico 0 b) (q : ℕ) :
    let V := exterior (tail H)
    let G := classicalGradient (chartArray H.Φ (d.product.metric r))
    let P := chartArray H.Φ (d.product.second d.space r)
    Weighted.MemSobolev V q G ∧ Weighted.MemSobolev V q P ∧
    Weighted.unweightedNorm V q G + Weighted.unweightedNorm V q P ≤
      ENNReal.ofReal (U C b' κ A q) := by
  have hsub : exterior (tail H) ≤ exterior (2*H.R) :=
    fun _ hx => (lt_trans (by unfold tail; linarith [H.pos] : 2*H.R < tail H) hx)
  obtain ⟨h₁,h₂,hh⟩ := (d.normal_chart hd C hb hJ hbb hκ hA hk hp hr).1.mem_dilate C q
  obtain ⟨hg,eg⟩ := Restart.NormalBounds.smaller_weak h₁ hsub
  obtain ⟨hk,ek⟩ := Restart.NormalBounds.smaller_weak h₂ hsub
  exact ⟨hg,hk,(add_le_add eg ek).trans hh⟩

end Curvature.Development
