import Curvature.Exterior.GraphJets.Radii
import Curvature.Exterior.GraphJets.Equation
import Curvature.Exterior.GraphJets.Model.Cartesian
import Curvature.Extension.Classical.Final.Dyadic.Scaling

/-!
# Quantitative graph regularity on the nested balls

For `st:fd094-1:graph-jets`, start with the order-two array in L¹².
At every subsequent stage the new highest derivative is in L⁶.
Take the operator norm of this derivative for the induction and
keep the Hölder bound separately for the final estimate.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets

open Interior (Space O μ)
open Extension.Ball.Density (D₂)
open Extension.Classical (holderNorm)
open Optical.JetProducts (jet)

structure Base (g : Space → ℝ) (b K : ℝ) : Prop where
  jet_le : ∀ z ∈ O (radius 1), jet 1 g z ≤ K*b
  mem : MemLp (D₂ g) 12 (μ (radius 1))
  high : (eLpNorm (D₂ g) 12 (μ (radius 1))).toReal ≤ K*b

structure Level (q : ℕ) (g : Space → ℝ) (b K : ℝ) : Prop where
  jet_le : ∀ z ∈ O (radius q), jet q g z ≤ K*b
  mem : MemLp (iteratedFDeriv ℝ (q+1) g) 6 (μ (radius q))
  high : (eLpNorm (iteratedFDeriv ℝ (q+1) g) 6 (μ (radius q))).toReal ≤ K*b

variable {p : Parameters} {η τ M H : ℝ} {f : Fields} {j : ℕ} {c : Space} {C : ℕ → ℝ}
    {d : Comparison p η f j c τ M C} {Y : ℝ × Space → Space}

theorem sizes (h : Buffered d H Y) :
    0 ≤ f.amplitude j ∧ f.amplitude j ≤ f.enlarged η j ∧ f.enlarged η j ≤ 2 := by
  have hr : 1 ≤ Exterior.radius j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have he : η^2 ≤ 1 := by simpa using pow_le_pow_left₀ d.input.small.1 d.input.small.2 2
  have he' := (div_le_self (sq_nonneg η) hr).trans he
  exact ⟨d.input.amplitude_nonneg _,le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (zero_le_one.trans hr)),
    (add_le_add h.amplitude he').trans_eq (by norm_num)⟩

theorem jet_of_holder {v : Space → ℝ} {q : ℕ} {r b α : ℝ}
    (hv : ContDiffOn ℝ ∞ v (O r)) (hb : 0 ≤ b)
    (h : holderNorm (O r) q α v ≤ ENNReal.ofReal b) {z : Space} (hz : z ∈ O r) :
    jet q v z ≤ 3^q*b := by
  have he := hv.contDiffAt (isOpen_ball.mem_nhds hz)
  refine (Model.of_partials (m := q) (by decide : 1 ≤ 3) he hb ?_).trans_eq (by norm_num)
  intro β hl
  have hβ : β ∈ Sobolev.indices 3 q := Sobolev.mem_indices.mpr hl
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ofReal_norm]
  exact (Extension.Classical.Final.partial_le_holderNorm v hz q α ⟨β,hβ⟩).trans h

end Curvature.Exterior.GraphJets
