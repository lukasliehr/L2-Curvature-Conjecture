import Curvature.Initial.Inversion.Integrals.Operators
import Curvature.Initial.Differentiate

/-!
# Smooth outputs of the annular branches

Definition `st:initial-inversion:setting` (2). The spatial regularity
theorem for bounded frequency support applies separately to the two
signs and each of the two metric amplitudes. The inverse Fourier
representative is the same integral for the flat phase.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.Inversion
open Parabolic.Graph (Field)
open Fourier.Normalization (representative)

local notation "A" => (ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2))

theorem integral_smooth {v : Seed} {b : Amplitude}
    (hv : ContMDiff A 𝓘(ℝ,ℝ) ∞ v) (hb : ContMDiff A 𝓘(ℝ,ℂ) ∞ b) (h : Dstar) :
    ContDiff ℝ ∞ (Differentiate.T v b h.val) :=
  Differentiate.smooth hv hb (band h).upper_pos (Lp.memLp h.val) (bounded h)

theorem flat_smooth (h : Dstar) : ContDiff ℝ ∞ (representative 1 (⇑h.val)) := by
  rw [← flat_eq]
  exact integral_smooth flat_smooth_phase contMDiff_const h

variable {g gbar : Field} {u : Seed} {R₀ : ℝ} (D : Data g gbar u R₀) (σ : Sign)

theorem M_smooth (h : Dstar) : ContDiff ℝ ∞ (M D σ h) :=
  integral_smooth (p_smooth D σ) (contMDiff_const (c := (1:ℂ))) h

theorem Q_smooth (h : Dstar) : ContDiff ℝ ∞ (Q D σ h) :=
  integral_smooth (p_smooth D σ) (amplitude_smooth D D.physical σ) h

theorem Qbar_smooth (h : Dstar) : ContDiff ℝ ∞ (Qbar D σ h) :=
  integral_smooth (p_smooth D σ) (amplitude_smooth D D.background σ) h

end Curvature.Initial.Inversion
