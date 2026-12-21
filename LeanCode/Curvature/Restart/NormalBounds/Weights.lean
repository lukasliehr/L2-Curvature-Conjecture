import Curvature.Restart.NormalBounds.Uniform
import Curvature.Restart.NormalBounds.Initial
import Curvature.Restart.WeightedData.Continuity

/-!
# Common weighted end estimates

The output exterior has radius 4R+2. Its weight bound depends on
the fixed initial classes and common real bounds. Continuity uses
the individual development, including any terminal face.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.NormalBounds

open Harmonic (X metricMatrix volumeMeasure)
open ClassicalLapse (Ω Atlas Family EndData InitialCharts arrayConstant)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

open Weighted (MemWeighted weightedNorm exterior)
variable {D : MaximalData} {H : EndData D}

def W (C : InitialCharts H) (B κ : ℝ) (A : ℕ → ℝ) :=
  Exterior.weightedCost B (Λ H B κ) (M C B κ A) (U C B κ A 1)
    (weightedNorm (exterior (2*H.R)) 2 (-1/2) (metricMatrix H.Φ D.g - 1)).toReal
    (weightedNorm (exterior (2*H.R)) 1 (-3/2) (metricMatrix H.Φ D.k)).toReal

theorem tail_eq (H : EndData D) : 2*(2*H.R+1) = tail H := by unfold tail; ring

end Curvature.Restart.NormalBounds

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
    (hb : 0 < b) (hJ : J.carrier = Ico 0 b ∨ J.carrier = Icc 0 b) (hbb : b ≤ b')
    (hκ : 0 ≤ κ) (hA : ∀ j, 0 ≤ A j)
    (hk : ∀ s : J, s.val < b → tensorSize (d.product.riemannian d.space s) ⊤
      (Tensor.ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.labelledDatum s).P j ≤ ENNReal.ofReal (A j))
open Weighted (MemWeighted weightedNorm)
open Restart.NormalBounds (W tail tail_eq U_nonneg initial_g initial_k inner_sub)

include hd C hb hJ hbb hκ hA hk hp

theorem normal_weighted
    (hω : MemWeighted (exterior H.R) 2 (-1/2) (WaveAtlas.deviation H.Φ D.g))
    (hσ : MemWeighted (exterior H.R) 1 (-3/2) (WaveAtlas.array H.Φ D.k)) :
    Restart.Exterior.Path J.carrier (tail H) (d.endG H) (d.endK H) (W C b' κ A) := by
  have hs : Ico 0 b ⊆ J.carrier := by
    rcases hJ with he|he
    · exact he.ge
    · exact Ico_subset_Icc_self.trans he.ge
  obtain ⟨he,hK⟩ := d.normal_evolution hd C hb hs hbb hκ hA hk hp
  have hg : MemWeighted (exterior (2*H.R)) 2 (-1/2) (fun x => d.endG H 0 x - Restart.I) := by
    rw [(d.end_initial H).1]
    exact (initial_g H hω).restrict (inner_sub H)
  have hk₀ : MemWeighted (exterior (2*H.R)) 1 (-3/2) (d.endK H 0) := by
    rw [(d.end_initial H).2]
    exact (initial_k H hσ).restrict (inner_sub H)
  have hn := U_nonneg C b' κ A 1
  rcases hJ with ho|hc
  · have hh := he.weighted_data hbb hn hK hg hk₀
    rw [tail_eq,(d.end_initial H).1,(d.end_initial H).2] at hh
    rw [ho]
    exact hh
  · have hh := he.weighted_terminal hbb hn hK hg hk₀ (d.end_terminal hd H hb hc.ge)
    rw [tail_eq,(d.end_initial H).1,(d.end_initial H).2] at hh
    rw [hc]
    exact hh

end Curvature.Development
