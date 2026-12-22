import Curvature.Exterior.GraphFields.Normal.Formula
import Curvature.Exterior.SymbolJets.Calculus
import Curvature.Einstein.NormalFlow.Field

/-!
# Graph normal and induced metric relative to the flat state

For `st:fd094-1:graph-fields` apply the two jet difference estimates
on the same compact set of metric and slope pairs. The constant only
depends on the jet order and the supplied upper bound on the state
defect. Projection removes the flat time component of the normal.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphFields.Normal

open Einstein (X Mat SpatialVector eta spacePart)
open GraphJets (state state_mem state_smooth)
open GraphJets.Coefficients (State K K_compact induced_smooth)
open Sobolev (axis)
open Interior (O)
open Optical.JetProducts (jet)

variable {D : ℝ} {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}

theorem difference (m : ℕ) (hD : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ}
      {c z : SpatialVector} {C : ℕ → ℝ} {d : Comparison p η f j c τ M C}
      {Y : ℝ × SpatialVector → SpatialVector},
      Buffered d H Y → t ∈ Icc 0 (width f j) → z ∈ O (3/8) →
      jet m (fun w => state d Y t w - (eta.val,0)) z ≤ D →
      jet m (fun w => d.graphNormal Y t w - axis 0) z +
        jet m (fun w => d.graphMetric Y t w - 1) z ≤
          B * jet m (fun w => state d Y t w - (eta.val,0)) z := by
  let P₀ : State := (eta.val,0)
  let Z₀ := fun _ : SpatialVector => P₀
  let L := D + ‖P₀‖
  have hl : 1 ≤ L := hD.trans (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨A,hA,hN⟩ := Optical.JetProducts.difference opened K_compact subset smooth m hl
  obtain ⟨B,hB,hg⟩ := Optical.JetProducts.difference isOpen_univ K_compact (subset_univ _)
    induced_smooth.contDiffOn m hl
  refine ⟨A+B,hA.trans (le_add_of_nonneg_right (zero_le_one.trans hB)),?_⟩
  intro p η τ M H t f j c z C d Y h ht hz hu
  let Z := state d Y t
  have hs : ContDiffAt ℝ ∞ Z z := (state_smooth d h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hs₀ : ContDiffAt ℝ ∞ Z₀ z := contDiffAt_const
  have h₀ : jet m Z₀ z = ‖P₀‖ := SymbolJets.constant m P₀ z
  have hj : jet m Z z ≤ L := by
    have hh := Optical.JetProducts.add (u := Z - Z₀) (hs.sub hs₀) hs₀ m
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add hu h₀.le)
  have hj₀ : jet m Z₀ z ≤ L :=
    h₀.trans_le (le_add_of_nonneg_left (zero_le_one.trans hD))
  have hk : Z z ∈ K := state_mem d h ht hz
  have en : (fun w => d.graphNormal Y t w - axis 0) =ᶠ[𝓝 z] normal ∘ Z - normal ∘ Z₀ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact congrArg₂ (· - ·) (actual h ht hw) flat.symm
  have eg : (fun w => d.graphMetric Y t w - 1) =
      (fun P : State => GraphBounds.induced P.1 P.2) ∘ Z -
      (fun P : State => GraphBounds.induced P.1 P.2) ∘ Z₀ :=
    funext fun w => congrArg₂ (· - ·) (induced d Y t w) flat_metric.symm
  rw [Optical.JetProducts.congr en, eg, add_mul]
  exact add_le_add (hN hs hs₀ hk flat_mem hj hj₀) (hg hs hs₀ hk flat_mem hj hj₀)

theorem spatial (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))
    (m : ℕ) :
    jet m (fun w => spacePart (d.graphNormal Y t w)) z ≤
      jet m (fun w => d.graphNormal Y t w - axis 0) z := by
  have hn := (d.graphNormal_smooth h.inverse ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hd : ContDiffAt ℝ ∞ (fun w => d.graphNormal Y t w - axis 0) z :=
    hn.sub contDiffAt_const
  have he : (fun w => spacePart (d.graphNormal Y t w)) =
      Einstein.CanonicalData.spatialOut ∘ (fun w => d.graphNormal Y t w - axis 0) := by
    funext w
    rw [Function.comp_apply,map_sub,Einstein.CanonicalData.spatialOut_apply,
      Einstein.CanonicalData.spatialOut_apply]
    have hz : spacePart (axis 0) = 0 := by ext i; simp [spacePart,axis]
    rw [hz,sub_zero]
  rw [he]
  exact SymbolJets.post _ Einstein.NormalFlow.spacePart_le hd m

end Curvature.Exterior.GraphFields.Normal
