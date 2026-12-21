import Curvature.Graph.Ordered.Geometry.Parameters

/-!
# Weighted height and slope on extended labels

For `st:a15-graph:ordered`, all estimates use the same unique C¹
representative, also at points outside the working subdomains.
The shifted end weight is applied before taking the supremum.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Weighted.Elliptic (JacobiData)
open FirstJets (Ch Ch_pos slope)
open Labels (read working extended)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}

variable [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y] [NoncompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {ι : Type*} {b : ℕ → ℝ} {P : Input L ι Λ M b} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (D : JacobiData Y)
    (he : D.endChart = Z.E.Φ) (hr : D.core.R₀ = Z.params.R)
    {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (d : D.Member (P.metric α) (P.k α)) (hc : Z.E.Controlled (P.g α) Z.c.C)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false


omit [NoncompactSpace Y] in
theorem value_bound (Z : Plan L Λ M) (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (u : D.core.XSpace δ) (x : Y) :
    |rep D hd d u x| ≤ heightCost Z D hd * ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact (SmoothMap.rep_bound Z.selection D hd d Z.c.C u x).trans
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans (Labels.one_le_constant Z.selection D hd Z.c.C))
        (by norm_num : (1:ℝ) ≤ 2)) (norm_nonneg _))

include he hr hc in
theorem height_estimate (u : D.core.XSpace δ) (i : Strip.Index Z) :
    let V := Labels.larger Z.selection i
    let f := read Z.selection i (rep D hd d u)
    eLpNorm (V.weighted (-δ) f) ⊤ V.μ +
      eLpNorm (fderiv ℝ f) ⊤ V.μ ≤ ENNReal.ofReal (heightCost Z D hd) * ‖u‖ₑ := by
  intro V f
  let C := Labels.constant Z.selection D hd Z.c.C
  have hh := SmoothMap.rep_smooth D hd d u
  have ha := SmoothMap.rep_ae D hd d u
  have h := (Labels.chart_estimates Z.selection D he hr hd d hc u hh ha i).2.trans
    (mul_le_mul_left (SmoothMap.estimate_constant Z.selection D hd Z.c.C) _)
  have he₁ : eLpNorm (V.weighted (-δ) f) ⊤ V.μ ≤ ENNReal.ofReal C * ‖u‖ₑ := by
    cases i with
    | none =>
      exact (Labels.weighted_height Z.selection D he hr hd d u hh ha).trans
        (mul_le_mul_left ((le_add_self.trans le_self_add).trans
          (Labels.cost_le Z.selection D hd Z.c.C)) _)
    | some j =>
      have he' : V.weighted (-δ) f = f := by
        funext x
        change (1:ℝ) ^ (-δ) • f x = _
        rw [Real.one_rpow,one_smul]
      rw [he']
      exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans h)))
  have he₂ : eLpNorm (fderiv ℝ f) ⊤ V.μ ≤ ENNReal.ofReal C * ‖u‖ₑ :=
    (eLpNorm_congr_norm_ae (.of_forall fun x => (Labels.gradient_norm f x).symm)).le.trans
      (le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans h))))
  have hC := zero_le_one.trans (Labels.one_le_constant Z.selection D hd Z.c.C)
  rw [heightCost,two_mul,ENNReal.ofReal_add hC hC,add_mul]
  exact add_le_add he₁ he₂

include he hr hc in
theorem gradient_decay (u : D.core.XSpace δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 3*Z.params.R'-1 ≤ R ∧ ∀ x : X, R < ‖x‖ →
      ‖fderiv ℝ (read Z.selection none (rep D hd d u)) x‖ < ε := by
  obtain ⟨R,hR,h⟩ := Labels.end_decay Z.selection D he hr d hc hd u
    (SmoothMap.rep_smooth D hd d u) (SmoothMap.rep_ae D hd d u) ε hε
  exact ⟨R,hR,fun x hx => (Labels.gradient_norm _ x).symm.trans_lt (h x hx)⟩

end Curvature.Graph.Ordered
