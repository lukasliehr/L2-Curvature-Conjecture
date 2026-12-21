import Curvature.Parabolic.EnergySpace
import Curvature.Parabolic.Translation.Energy
import Curvature.Parabolic.Translation.Smooth

/-!
# Translating the three fields of the actual energy space

Lemma `st:parabolic:translation`. The real scalar translation is
the prescribed Fourier multiplier, including on both L² fields.
Its action on representatives and its joint smoothness at the
available orders are in `Translation.Action` and `Translation.Smooth`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Parabolic.Translation
open Sobolev (Domain)

variable {T s : ℝ} {d : ℕ} {hT : 0 < T}

private def base (s : ℝ) (d : ℕ) := realLower (by linarith : s ≤ s+1) d ℝ
private def middle (s : ℝ) (d : ℕ) := realLower (by linarith : s+1 ≤ s+2) d ℝ

def energy (h : Domain d) (u : Energy.realSpace hT s d) : Energy.realSpace hT s d :=
  Energy.transport hT (base s d) (middle s d) (realTranslate s h ℝ) (realTranslate (s+1) h ℝ) (realTranslate (s+2) h ℝ)
    (lower_comm (by linarith : s ≤ s+1) h) (lower_comm (by linarith : s+1 ≤ s+2) h) u

theorem fields (h : Domain d) (u : Energy.realSpace hT s d) :
    (∀ t, Energy.path (energy h u) t = realTranslate (s+1) h ℝ (Energy.path u t)) ∧
    (⇑(Energy.lift (energy h u)) =ᵐ[Energy.μ T] fun t => realTranslate (s+2) h ℝ (Energy.lift u t)) ∧
    (⇑(Energy.velocity (energy h u)) =ᵐ[Energy.μ T] fun t => realTranslate s h ℝ (Energy.velocity u t)) :=
  ⟨fun _ => rfl,(realTranslate (s+2) h ℝ).coeFn_compLpL (Energy.lift u),
    (realTranslate s h ℝ).coeFn_compLpL (Energy.velocity u)⟩

theorem energy_norm (h : Domain d) (u : Energy.realSpace hT s d) : ‖energy h u‖ = ‖u‖ :=
  Energy.transport_norm hT (base s d) (middle s d) (realTranslate s h ℝ) (realTranslate (s+1) h ℝ)
    (realTranslate (s+2) h ℝ) (lower_comm (by linarith : s ≤ s+1) h) (lower_comm (by linarith : s+1 ≤ s+2) h)
    (realTranslate_norm s h) (realTranslate_norm (s+1) h) (realTranslate_norm (s+2) h) u

theorem energy_zero (h : Domain d) {u : Energy.realSpace hT s d}
    (hu : u ∈ Energy.realZero hT s d) : energy h u ∈ Energy.realZero hT s d :=
  Energy.transport_zero hT (base s d) (middle s d) (realTranslate s h ℝ) (realTranslate (s+1) h ℝ)
    (realTranslate (s+2) h ℝ) (lower_comm (by linarith : s ≤ s+1) h) (lower_comm (by linarith : s+1 ≤ s+2) h) u hu

end Curvature.Parabolic.Translation
