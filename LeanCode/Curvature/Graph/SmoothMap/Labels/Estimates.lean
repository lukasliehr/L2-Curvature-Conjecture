import Curvature.Graph.SmoothMap.Labels.Second

/-!
# Uniform estimates for the actual graph labels

The larger domain supplies pointwise control even at the edge
of a working patch. Only the Hessian is read a.e. on the working
domain. All estimates retain the constant of the given cover.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap

open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (read working extended patch larger label)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y) (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem estimate_constant (Λ : ℝ) :
    Labels.estimateCost S D hd Λ ≤ ENNReal.ofReal (Labels.constant S D hd Λ) :=
  (le_self_add.trans le_self_add).trans (Labels.cost_le S D hd Λ)

private theorem norm_bound {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    {u : U} {v : V} {c : ℝ} (hc : 0 ≤ c) (h : ‖u‖ₑ ≤ ENNReal.ofReal c * ‖v‖ₑ) :
    ‖u‖ ≤ c * ‖v‖ := by
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (norm_nonneg _))).mp h

theorem rep_bound (Λ : ℝ) (u : D.core.XSpace δ) (x : Y) :
    ‖rep D hd d u x‖ ≤ Labels.constant S D hd Λ * ‖u‖ := by
  refine norm_bound (zero_le_one.trans (Labels.one_le_constant S D hd Λ)) ?_
  have h := (Labels.representative_bounds D hd d u (rep_smooth D hd d u) (rep_ae D hd d u)).2
  have hc : D.core.classicalBudget D.Λ hd ≤ Labels.estimateCost S D hd Λ :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  exact (le_iSup (fun x => ‖rep D hd d u x‖ₑ) x).trans
    (le_self_add.trans (h.trans (mul_le_mul_left ((hc.trans (estimate_constant S D hd Λ))) _)))

include hc in
theorem slope_bound (i : Labels.Index S) (u : D.core.XSpace δ) {x : X}
    (hx : x ∈ (label S i).target) :
    ‖fderiv ℝ (read S i (rep D hd d u)) x‖ ≤ Labels.constant S D hd Λ * ‖u‖ := by
  rw [← Labels.gradient_norm]
  refine norm_bound (zero_le_one.trans (Labels.one_le_constant S D hd Λ)) ?_
  have h := Labels.gradient_sup S D hd d hc u (rep_smooth D hd d u) (rep_ae D hd d u) i hx
  have hl : Labels.supCost D hd Λ ≤ Labels.estimateCost S D hd Λ :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  exact h.trans (mul_le_mul_left (hl.trans (estimate_constant S D hd Λ)) _)

include he hr hc in
theorem weak_bounds (i : Labels.Index S) (u : D.core.XSpace δ) :
    eLpNorm (fderiv ℝ (read S i (rep D hd d u))) 3 (patch S i).μ ≤
        ENNReal.ofReal (Labels.constant S D hd Λ) * ‖u‖ₑ ∧
    (patch S i).size (1/2-δ) 2 (Graph.second (working S i) (read S i (rep D hd d u))) ≤
        ENNReal.ofReal (Labels.constant S D hd Λ) * ‖u‖ₑ := by
  obtain ⟨hl,hu⟩ := Labels.chart_estimates S D he hr hd d hc u
    (rep_smooth D hd d u) (rep_ae D hd d u) i
  have h := hl.trans (hu.trans (mul_le_mul_left (estimate_constant S D hd Λ) _))
  refine ⟨?_,(second_size (patch S i) _ _).trans (le_add_self.trans h)⟩
  have hh : eLpNorm (fderiv ℝ (read S i (rep D hd d u))) 3 (patch S i).μ =
      eLpNorm (Sobolev.classicalGradient (read S i (rep D hd d u))) 3 (patch S i).μ :=
    eLpNorm_congr_norm_ae (.of_forall fun x => (Labels.gradient_norm _ x).symm)
  exact hh.trans_le (le_add_self.trans (le_self_add.trans (le_self_add.trans h)))

theorem ambient_size {U : Type*} [NormedAddCommGroup U] {C : ℝ}
    (z : Rectangle.Domain U) :
    ENNReal.ofReal C * ‖z.snd‖ₑ ≤ ENNReal.ofReal (1+C) * ‖z‖ₑ := by
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) ?_
  rw [← ofReal_norm,← ofReal_norm,WithLp.prod_norm_eq_of_L1]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (norm_nonneg _))

end Curvature.Graph.SmoothMap
