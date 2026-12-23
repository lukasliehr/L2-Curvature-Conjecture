import Curvature.LowReference.SliceData
import Curvature.ProductSlab.Impulse.BirthBounds
import Curvature.ProductSlab.ShortWave.Constants
import Curvature.Recovery.Budgets.Entries

/-!
# Input for the retained reference budgets

Definition `st:fd179-1:prefix`. The numbers `M, K_ℓ, C_g, C_wave ≥ 1`, the dyadic `R_* ≥ 1` and the
Hessian family with its tolerances are fixed before every datum. A datum is one product
`[0,S] × ℝ³` with its frame, its normalized potential and its pair of signed phases, with the fields
(a), (b) of `st:fd179-1:low` at the intrinsic size `η = Mε`, the chart data of
`st:fm179-2:slice-data`, the fixed phase data with `K_ph = 2` and the short datum of
`st:fm161-2:short-data` on the same product, frame and phases. All levels of both phases are taken.
-/

open Filter MeasureTheory Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.Budgets

open LowReference (ProductEstimates SliceTolerances WaveEstimates)
open ProductSlab (chartConstant shortWaveConstant)
open ProductSlab.FixedPhase (atomConstant)
open ProductSlab.Impulse (ShortChart ShortData)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

/-- The parameters of `st:fd179-1:prefix`, fixed before every datum. -/
structure PrefixConstants where
  /-- the ratio `M` of the intrinsic size `η` to `ε` -/
  M : ℝ
  /-- the bound `K_ℓ` of the curvature and the rotations of the leaves -/
  Kl : ℝ
  /-- the constant `C_g` of the fields (a), (b) -/
  Cg : ℝ
  /-- the constant `C_wave` of the short waves -/
  Cwave : ℝ
  /-- the dyadic scale `R_*` -/
  R : ℝ
  /-- the Hessian family `p ↦ M_p` -/
  family : ℝ → ℝ
  /-- the tolerance `γ` of the metric -/
  γ : ℝ
  /-- the tolerance `β_ℓ` of the balls of radius `R_*` -/
  β : ℝ
  one_le_M : 1 ≤ M
  one_le_Kl : 1 ≤ Kl
  one_le_Cg : 1 ≤ Cg
  one_le_Cwave : 1 ≤ Cwave
  dyadic : ∃ k : ℕ, R = 2 ^ k
  tolerances : SliceTolerances family γ β

theorem PrefixConstants.one_le_R (κ : PrefixConstants) : 1 ≤ κ.R := by
  obtain ⟨k,hk⟩ := κ.dyadic
  exact hk ▸ one_le_pow₀ one_le_two

/-- Field (2) of `st:fd179-1:prefix`, the short datum of `st:fm161-2:short-data` on the wave product
`D` at the graph weight `0 < θ ≤ 1`, with the first test `C_U²C_I'α ≤ 1/2` and the numerical test
of `C_wave`. The second test is the field `small` of the short data. The chart has its own constants
`Λ, K, ε, M`. -/
structure ShortDatum {S : ℝ} (D : ProductSlab.Data S) (Cwave : ℝ) where
  {Λ K ε M θ N C_S Kb : ℝ}
  /-- the space `X_*` of the spectral pairs -/
  Space : Type u
  [normed : NormedAddCommGroup Space]
  [space : NormedSpace ℂ Space]
  [complete : CompleteSpace Space]
  [separable : SeparableSpace Space]
  chart : ShortChart D Λ K ε M θ N
  data : ShortData chart C_S Kb Space
  first : data.impulse.C_U ^ 2 * data.impulse.C_I * data.alpha ≤ 1 / 2
  wave_le : shortWaveConstant K Kb data.C_i data.M_n ≤ Cwave

attribute [instance] ShortDatum.normed ShortDatum.space ShortDatum.complete ShortDatum.separable

/-- **Definition** `st:fd179-1:prefix`. A datum of the size `η = Mε` on `[0,S] × ℝ³` for the fixed
parameters `κ`. -/
structure PrefixDatum (κ : PrefixConstants) (S : ℝ) extends ReferenceProduct S where
  ε : ℝ
  pos : 0 < ε
  le_one : ε ≤ 1
  size_le : κ.M * ε ≤ 1
  /-- (a) of `st:fd179-1:low` at the size `η = Mε` -/
  product : ProductEstimates toReferenceProduct.framed κ.Cg (κ.M * ε)
  /-- (b) of `st:fd179-1:low` at the size `η = Mε` -/
  estimates : WaveEstimates toReferenceProduct.framed toReferenceProduct.entries κ.Cg (κ.M * ε)
  /-- the chart data of `st:fm179-2:slice-data` -/
  slices : jet.SliceData κ.R κ.Kl κ.family κ.γ κ.β
  /-- the two fixed signed phases of `st:fm145-1:fixed-phase` with `K_ph = 2` -/
  fixed : toReferenceProduct.framed.FixedPhases toReferenceProduct.faces.u 2
  /-- the short datum of the same product, frame and phases -/
  short : ShortDatum.{u} toReferenceProduct.wave κ.Cwave

end Curvature.Recovery.Budgets
