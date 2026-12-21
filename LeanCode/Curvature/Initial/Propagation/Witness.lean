import Curvature.Initial.Propagation.End

/-!
# Applying the chosen improvement witness

Fix the cutoff input, the orthogonal chart and the incoming solution.
Every use of the witness below uses the same normalized fields and the
same tuple of constants.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Propagation
open Parabolic
open Parabolic.Graph (Field)
open Continuity (times Incoming)
open Local (rotate)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)

variable {c : Choices} {A : Setup c} {p : Parameters A} {C D CL CG εL : ℝ}
    (h : Improvement.Witness p C D CL CG εL)
    (d : CutoffInput p) (hd : d.d.η.toReal ≤ εL)
    (hp : Continuity.Prepared C d.d.η.toReal d.g d.k)
    {Q : RicciCoordinates.Mat 3} (hQ : NormalizedPrefix.Axes Q)
    {S : WithTop ℝ} (u : Incoming (rotate Q d.g) (rotate Q d.k) S)
    (hf : ∀ t ∈ times (-1), ∀ y, u.solution.f (t,y) = t)

include h hd hp hQ hf

theorem on_prefix {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 2) (hs : (b:WithTop ℝ) < S)
    (hist : History b (rotate Q d.g) u.solution.f u.solution.dt) :
    Result C d.d.η.toReal D CL CG d.g d.k Q u b := by
  have he : D ≤ CL :=
    (show D ≤ D^3 from by simpa using pow_le_pow_right₀ h.D_one (by decide : 1 ≤ 3)).trans h.local_bound
  have hl := (mul_le_mul_of_nonneg_right he hp.positive_size.le).trans (h.lapse_small hd)
  exact of_history u hp hQ hf hb hs hist h.D_one hl fun _ hn hB => h.apply_boot hd hn hB

theorem of_witness (hS : ((-1:ℝ):WithTop ℝ) < S)
    (hr : Local.Maximal.Restart (rotate Q d.g) (rotate Q d.k))
    (hist : ∀ b ∈ Icc (-1:ℝ) 2, (b:WithTop ℝ) < S →
      Nonempty (History b (rotate Q d.g) u.solution.f u.solution.dt)) :
    ((2:ℝ):WithTop ℝ) < S ∧ ∀ b ∈ Icc (-1:ℝ) 2,
      Result C d.d.η.toReal D CL CG d.g d.k Q u b := by
  have H (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 2) (hs : (b:WithTop ℝ) < S) :=
    on_prefix h d hd hp hQ u hf hb hs (hist b hb hs).some
  have hh := past u hp hQ hr hS (h.lapse_small hd) (h.geometry_small hd).1 H
  exact ⟨hh,fun b hb => H b hb ((WithTop.coe_le_coe.mpr hb.2).trans_lt hh)⟩

end Curvature.Initial.Propagation
