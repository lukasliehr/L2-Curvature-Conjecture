import Curvature.Registration.Global.Apriori.Strict
import Curvature.Registration.Global.Apriori.Continuation

/-!
# Uniform a priori estimates on the available forward interval

Corollary 120.27 (`st:global-maximal:a-priori`). The continuity
hypotheses are used only to propagate the two real provisional tests.
All final estimates are in extended order with explicit finiteness.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Global.Scales

open Harmonic (X)
open Temporal (Leaf)
open Extension.Classical (Choices Setup)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    (S : Scales.{u,v,w,z,a,b} s cStar Cext M η)

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)


variable (h : d.Standing) (hL : d.ConditionL)
    (hfin : ∀ s : J, d.curvatureSize s < ⊤ ∧ d.radius s < ⊤)
    (hcurv : Continuous (fun s : J => (d.curvatureSize s).toReal))
    (hvol : Continuous (fun s : J => (d.radius s).toReal))
    (hK : 0 ≤ K) (hv : 0 < v₀)
    (hsmall : 2*S.CR*(d.curvatureSize ⟨0,J.zero⟩).toReal < K)
    (hlarge : v₀ ≤ (volumeRadius D.metric 1).toReal / (2*S.CV))

include h hL hfin hcurv hvol hK hv hsmall hlarge

theorem apriori (ht : ∀ u : J, u.val ≤ S.T hK hv) (b : J) : S.Bounds d b := by
  refine S.improvement (K := K) (v₀ := v₀) d h hL b ?_ (ht b)
  apply provisional_of_real d hfin hK hv
  refine two_comparisons hcurv hvol (S.initial_comparisons d hfin hv hsmall hlarge) ?_ b
  intro u hu
  have hp := provisional_of_real d hfin hK hv hu
  have H := S.improvement d h hL u hp (ht u)
  exact S.strict_comparisons d hfin hv hsmall hlarge H.curvature H.volume

theorem apriori_interval {t₁ : ℝ} (hJ : J.carrier = Icc 0 t₁ ∨ J.carrier = Ico 0 t₁)
    (ht : t₁ ≤ S.T hK hv) (b : J) : S.Bounds d b := by
  refine S.apriori d h hL hfin hcurv hvol hK hv hsmall hlarge ?_ b
  intro u
  rcases hJ with he|he
  · exact (he.subset u.property).2.trans ht
  · exact (he.subset u.property).2.le.trans ht

end Curvature.Registration.Global.Scales
