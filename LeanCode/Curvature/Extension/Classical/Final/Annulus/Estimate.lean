import Curvature.Extension.Classical.Final.Annulus.Exterior
import Curvature.Extension.Classical.Final.Source
import Curvature.Extension.Classical.Interior

/-!
# Choosing the annular threshold before the data and the order

The estimate for the actual source is uniform in the scale R ≥ 4.
Choose the interior threshold divided by that source constant, and
only then choose the Hölder constants at each order.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Classical.Final
open Boundary Interior

/-- The rescaled equations required to apply the interior estimate. -/
def RescaledEquations (c : Choices) : Prop :=
  ∀ {d : Data} {s : Low.Param → Correction} (w : Fields c d s) {R E : ℝ},
    4 ≤ R → Integrable w.f → Integrable (rescaleSource R w.f) →
    lpNorm (rescaleSource R w.f) 1 volume +
      lpNorm (rescaleSource R w.f) 2 (volume.restrict (shellG : Set X)) ≤ E →
    System c.transition R E (rescaleSource R w.f) (rescaleCorrection R w.v)

theorem annulus_estimate (c : Choices) (C : ℝ) (hC : 0 ≤ C) (hs : RescaledEquations c) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧
      ∀ {d : Data} {s : Low.Param → Correction} (w : Fields c d s),
      d.δ.toReal ≤ 1 → d.δ.toReal ≤ σ → ‖w.z‖ ≤ C * d.δ.toReal →
      AnnulusBound (fun x => w.g x - eSym) w.k m c.α B d.δ.toReal := by
  obtain ⟨A, hA, ha⟩ := source_bounds C hC
  obtain ⟨ε, hε, _, h⟩ := annulus_higher c.transition c.α_range
  have ha₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨ε / A, div_pos hε ha₀, fun m => ?_⟩
  obtain ⟨B,hB,hb⟩ := h m
  refine ⟨B * A, mul_pos hB ha₀, fun {d s} w hd hm hz R hR => ?_⟩
  have hr : 0 < R := by linarith
  obtain ⟨hi, hsc⟩ := ha (d := d) (c := c) (z := w.z) (f := w.f)
    hd hz w.in_ball (field_phi w) w.f_rep
  obtain ⟨hr', he⟩ := hsc R hR
  have hsmall : A * d.δ.toReal / R ≤ ε := by
    have hu := (le_div_iff₀ ha₀).mp hm
    rw [div_le_iff₀ hr, mul_comm A]
    exact hu.trans (le_mul_of_one_le_right hε.le (by linarith))
  rw [annulus_norms w hR]
  exact (hb (hs w hR hi hr' he) hsmall).trans_eq (congrArg ENNReal.ofReal (by ring))

end Curvature.Extension.Classical.Final
