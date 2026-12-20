import Curvature.Wave.ConeEstimate
import Curvature.Wave.Uniqueness

/-!
# Finite propagation and local uniqueness

Proposition 18.8 (`sc:wave:finite-propagation`). The energy inequality
`cone_estimate_at_maximum` proves (1). Here we specialize its consequences
without retaining any energy estimate as a hypothesis. The speed criterion
is proved separately, without assuming the resulting speed inequality.
-/

open Filter MeasureTheory Metric Set Topology

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T R v lam Λ : ℝ} {D : Set (Point d)}
    {x₀ : Eucl d} {U F V G : Point d → Eucl q}

/-- (2) Vanishing on the cone, including the terminal slice if nonempty. -/
theorem cone_vanishes
    (hS : S.RegularOn T D) (hR : 0 < R) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (hl : 0 < lam) (hΛ : lam ≤ Λ) (hc : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hs : ∀ p ∈ closedCone T R v x₀, S.SpeedAt v p)
    (hF : ContinuousOn F D) (hU : Regular T D U) (hu : S.Solves T D U F)
    (hf : ∀ p ∈ cone T R v x₀, F p = 0) (h₀ : ∀ x ∈ ball x₀ R, U (0, x) = 0) :
    ∀ p ∈ cone T R v x₀, U p = 0 :=
  ConeEstimate.vanishes (coneEstimate d q) hS hR hv hD hl hΛ hc hs hF hU hu hf h₀

/-- (3) Data and source comparisons are confined to the open sections. -/
theorem cone_unique
    (hS : S.RegularOn T D) (hR : 0 < R) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (hl : 0 < lam) (hΛ : lam ≤ Λ) (hc : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hs : ∀ p ∈ closedCone T R v x₀, S.SpeedAt v p)
    (hF : ContinuousOn F D) (hU : Regular T D U) (hu : S.Solves T D U F)
    (hG : ContinuousOn G D) (hV : Regular T D V) (hw : S.Solves T D V G)
    (hf : EqOn F G (cone T R v x₀)) (h₀ : ∀ x ∈ ball x₀ R, U (0, x) = V (0, x)) :
    EqOn U V (cone T R v x₀) :=
  ConeEstimate.unique (coneEstimate d q) hS hR hv hD hl hΛ hc hs hF hU hu hG hV hw hf h₀

/-- (2) on the relative open cone, assuming only pointwise positivity. -/
theorem cone_vanishes_relative
    (hS : S.RegularOn T (cone T R v x₀)) (hv : 0 ≤ v)
    (hpos : ∀ p ∈ cone T R v x₀, S.PositiveAt p) (hs : ∀ p ∈ cone T R v x₀, S.SpeedAt v p)
    (hF : ContinuousOn F (cone T R v x₀)) (hU : Regular T (cone T R v x₀) U)
    (hu : S.Solves T (cone T R v x₀) U F)
    (hf : ∀ p ∈ cone T R v x₀, F p = 0) (h₀ : ∀ x ∈ ball x₀ R, U (0, x) = 0) :
    ∀ p ∈ cone T R v x₀, U p = 0 :=
  ConeEstimate.vanishes_relative (coneEstimate d q) hS hv hpos hs hF hU hu hf h₀

/-- (3) on the relative open cone, with no uniform bound at the edge. -/
theorem cone_unique_relative
    (hS : S.RegularOn T (cone T R v x₀)) (hv : 0 ≤ v)
    (hpos : ∀ p ∈ cone T R v x₀, S.PositiveAt p) (hs : ∀ p ∈ cone T R v x₀, S.SpeedAt v p)
    (hF : ContinuousOn F (cone T R v x₀)) (hU : Regular T (cone T R v x₀) U)
    (hu : S.Solves T (cone T R v x₀) U F)
    (hG : ContinuousOn G (cone T R v x₀)) (hV : Regular T (cone T R v x₀) V)
    (hw : S.Solves T (cone T R v x₀) V G)
    (hf : EqOn F G (cone T R v x₀)) (h₀ : ∀ x ∈ ball x₀ R, U (0, x) = V (0, x)) :
    EqOn U V (cone T R v x₀) :=
  ConeEstimate.unique_relative (coneEstimate d q) hS hv hpos hs hF hU hu hG hV hw hf h₀

/-- A continuous limiting value is zero at each individually attained boundary
point, including a cone vertex. Two solutions use `equal_limits_on_cone`. -/
theorem zero_limit_on_cone (hR : 0 < R) (h : ∀ p ∈ cone T R v x₀, U p = 0)
    {p : Point d} (hp : p ∈ closedCone T R v x₀) {u : Eucl q}
    (hu : Tendsto U (𝓝[cone T R v x₀] p) (𝓝 u)) : u = 0 :=
  equal_limits_on_cone (V := fun _ => 0) hR (fun p hp => h p hp) hp hu tendsto_const_nhds

end Curvature.Wave
