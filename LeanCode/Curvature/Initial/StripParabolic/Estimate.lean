import Curvature.Initial.StripParabolic.Path

/-!
# From the two graph identities to the parabolic estimate

Apply the planar estimate to the actual time jet, and the
coefficient bounds to the two identities on every closed slice.
All smallness constants are common to the allowed orders.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open BranchEnergy (down)
open MeasurableScale (Data jet)

def flatLaplace (p : Scalar) : Scalar := fun y => ∑ i, part i (part i p) y

structure Identities (r : ℝ) (S : ℝ → Slice) (p n h : Label → ℂ) : Prop where
  normal : ∀ s ∈ times r, slab n s = (S s).inverse *
    (slab (jet r p [none]) s - (S s).drift (slab p s))
  heat : ∀ s ∈ times r, slab (jet r p [none]) s - flatLaplace (slab p s) =
    (S s).residual (slab p s) (slab (jet r p [none]) s) (slab h s)

theorem estimate {r M δ b : ℝ} {S : ℝ → Slice} {p n h : Label → ℂ}
    (hp : Data r p) (hn : Data r n) (hh : Data r h) (he : Identities r S p n h)
    (hz : ∀ y, p (-2,y) = 0) (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hs : δ ≤ threshold M)
    (hS : ∀ s ∈ times r, (S s).Bounds M δ) (o : Order b) :
    mixed r (b+2) p + top r (b+1) p + mixed r b n ≤ ENNReal.ofReal (cost M) * mixed r b h := by
  let P := path hp
  let N := path hn
  let H := path hh
  have ha (s : ℝ) (ht : s ∈ times r) : Represents (slab p s) (down (b+2) o.high (P.val s)) :=
    (path_rep hp ht).lower o.high
  have hq (s : ℝ) (ht : s ∈ times r) :
      Represents (slab (jet r p [none]) s) (down b o.base (P.dt s)) :=
    (path_dt hp ht).lower o.base
  have hw (s : ℝ) (ht : s ∈ times r) : ContDiff ℝ ∞ (slab p s) := hp.slice_smooth [] ht
  have hv := absorb P N H o hp.lower hp.upper (path_zero hp hz) hM hδ hs
  have h₁ : ∀ s ∈ times r, ‖residual P o s‖ ≤ M^2 * ‖down b o.base (H.val s)‖ +
      8*M^2*δ * (‖down (b+2) o.high (P.val s)‖ + ‖down b o.base (P.dt s)‖) := by
    intro s ht
    have hu := BranchEnergy.rep_sub (hq s ht) (BranchEnergy.laplace_rep (ha s ht) (hw s ht))
    change Represents (slab (jet r p [none]) s - flatLaplace (slab p s)) (residual P o s) at hu
    rw [he.heat s ht] at hu
    exact ((hS s ht).residual o.abs o.step (Controlled.exact_norm (ha s ht)) (hw s ht)
      (Controlled.exact_norm (hq s ht))
      (Controlled.exact_norm ((path_rep hh ht).lower o.base))).norm_le hu
  have h₂ : ∀ s ∈ times r, ‖down b o.base (N.val s)‖ ≤
      M * (‖down b o.base (P.dt s)‖ + 2*(M*δ*‖down (b+2) o.high (P.val s)‖)) := by
    intro s ht
    have hu := (path_rep hn ht).lower o.base
    rw [he.normal s ht] at hu
    exact ((hS s ht).normal o.abs o.step (Controlled.exact_norm (ha s ht)) (hw s ht)
      (Controlled.exact_norm (hq s ht))).norm_le hu
  rw [mixed_eq hp o.high,mixed_eq hn o.base,mixed_eq hh o.base]
  refine (add_le_add (add_le_add le_rfl (top_le hp o.trace)) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (P.bulk_nonneg _ _) (P.top_nonneg hp.lower.le _ _),
    ← ENNReal.ofReal_add (add_nonneg (P.bulk_nonneg _ _) (P.top_nonneg hp.lower.le _ _))
      (N.bulk_nonneg _ _),
    ← ENNReal.ofReal_mul (zero_le_one.trans (cost_one hM))]
  exact ENNReal.ofReal_le_ofReal (hv h₁ h₂)

end Curvature.Initial.StripParabolic
