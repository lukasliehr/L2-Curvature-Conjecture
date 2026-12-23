import Curvature.Aggregation.PrefixData.Norms
import Curvature.Optical.Buffer.Angular.OrdinaryLengths

/-!
# The first face coefficients of a phase

For `st:fd147-3:parameters` and `st:fd147-3:magnitudes`. The covector `G_b = d_P log b` with its
projected derivatives, the form of `∇_PN`, the vector `α_N = ∇_NN` and their lengths are defined for
every increasing phase. The sum of the five lapse and coefficient norms uses the faces and sections
of `u_-` at all angles and levels.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Chart (Form)
open Dispersive.Rays (TransportedDatum)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event minus)

section Phase
variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) (θ : Sphere)

/-- The covector `G_b = d_P log b` of the sections, extended by `Π`. -/
def logSlope (q : Event) : Event [×1]→L[ℝ] ℝ := one (P.gradP θ (fun p => Real.log (P.b p θ)) q)

/-- The form `(Y,Z) ↦ g_t(∇_{ΠY}N,Z)` of the derivative `∇_PN` in the directions of the sections. -/
def normalScreen (q : Event) : Form Event :=
  (D.slice q).bilinearComp ((PhaseSlab.covE D q fun p => PhaseSlab.normal P p θ).comp (P.proj q θ))
    (.snd ℝ ℝ Space)

/-- The slice vector `α_N = ∇_NN`. -/
def normalTurn (q : Event) : Space :=
  PhaseSlab.covE D q (fun p => PhaseSlab.normal P p θ) (P.N q θ)

/-- The length `|G_b|`. -/
def slopeLength (q : Event) : ℝ := P.size q θ (logSlope P θ q)

/-- The length `|D_PG_b|` of the derivative in the projected connection. -/
def slopeScreen (q : Event) : ℝ := P.size q θ (P.nabla θ (logSlope P θ) q)

/-- The length `|D_L^PG_b|`. -/
def slopeNull (q : Event) : ℝ := P.size q θ (P.DP θ (logSlope P θ) q (P.L q θ))

/-- The length `|∇_PN|`, the metric square sum over both slots. -/
def screenTurnLength (q : Event) : ℝ := PhaseSlab.size D q (two (normalScreen P θ q))

/-- The length `|∇_NN|`. -/
def normalTurnLength (q : Event) : ℝ := D.length q (normalTurn P θ q)

/-- The length `|∇f|` of the full slice gradient. -/
def gradientLength (D : NormalSlab J Space Space) (f : Event → ℝ) (q : Event) : ℝ :=
  D.length q (D.grad q f)

/-- The length `|k|` of the second form of the slices. -/
def secondLength (D : NormalSlab J Space Space) (q : Event) : ℝ :=
  PhaseSlab.size D q (two (Buffer.secondForm D q))

/-- `|k|` and `|∇log n|` are the ordinary lengths of the phase. -/
theorem slice_lengths (q : Event) : Buffer.ordinaryLength P θ .k q = secondLength D q ∧
    Buffer.ordinaryLength P θ .acc q = gradientLength D (fun p => Real.log (D.n p)) q := ⟨rfl,rfl⟩

theorem lengths_nonneg (f : Event → ℝ) (q : Event) : 0 ≤ slopeLength P θ q ∧
    0 ≤ slopeScreen P θ q ∧ 0 ≤ slopeNull P θ q ∧ 0 ≤ screenTurnLength P θ q ∧
      0 ≤ normalTurnLength P θ q ∧ 0 ≤ gradientLength D f q ∧ 0 ≤ secondLength D q :=
  ⟨P.size_nonneg _,P.size_nonneg _,P.size_nonneg _,PhaseSlab.size_nonneg D _,Real.sqrt_nonneg _,
    Real.sqrt_nonneg _,PhaseSlab.size_nonneg D _⟩

end Phase

/-- The sum of the five lapse and coefficient norms of the phase `u_-`: `G_b` in the own `L⁶` norm
and in `L⁴` of the sections, `D_PG_b` in the own `L²` norm, `k` in `L⁶(dV)` and `sup|∇log n|`. -/
def coefficientSum {S : ℝ} (T : TransportedDatum S) : ℝ≥0∞ :=
  ownNorm T univ 6 (fun q θ => slopeLength (T.phase minus) θ q) +
    sectionNorm T univ 4 (fun q θ => slopeLength (T.phase minus) θ q) +
    ownNorm T univ 2 (fun q θ => slopeScreen (T.phase minus) θ q) +
    eLpNorm (secondLength T.slab) 6 (PhaseSlab.slabVolume T.slab) +
    ⨆ q ∈ Icc 0 S ×ˢ (univ : Set Space),
      ‖gradientLength T.slab (fun p => Real.log (T.slab.n p)) q‖ₑ

end Curvature.Aggregation.PrefixData
