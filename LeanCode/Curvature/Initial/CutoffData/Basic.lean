import Curvature.Initial.Annulus.InputBounds.Basic
import Curvature.Initial.Dyadic
import Curvature.Initial.ForcedStrip.Variation
import Curvature.Initial.RadialCutoff

/-!
# Fixed choices for the normalized Cartesian cutoff

Definition `st:fm057-2:cutoff-data`. The spectral cutoff is obtained
from the very same planar cutoff. The order-64 heat profile and the
low constants are fixed before the input. The Cartesian cutoff may
be left free during the selection of the incoming strip.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CutoffData
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open ForcedStrip (Phase Types Direction AngularEstimates)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A}

/-- The five types, in contravariant and covariant slot order. -/
def types : Types where
  members := {(0,0),(1,0),(0,1),(1,1),(0,2)}
  scalar := by decide
  vector := by decide
  covector := by decide
  operator := by decide
  covariant := by decide

theorem angular_orders {CL : ℝ} {g : Field} {F : Phase}
    (h : AngularEstimates CL g F) (w : Sphere) (d : Direction w) :
    F.ParabolicBound w g CL 0 (F.v w g d) ∧
    F.ParabolicBound w g CL (-3/2) (F.r w g d) ∧
    F.ParabolicBound w g CL (-1/2) (F.secondLapse w g d) :=
  ⟨h.first w d,h.normal w d,h.second w d⟩

structure Choices (p : Parameters A) where
  dyadic : Dyadic
  standard : dyadic.cutoff = Heat.Bands.Cutoff.standard
  C₀ : ℝ
  D : ℝ
  CL : ℝ
  εL : ℝ
  constant : 1 ≤ C₀
  bootstrap : 1 ≤ D
  local_bound : 1 ≤ CL
  positive : 0 < εL

namespace Choices
variable (a : Choices p)

theorem of_constants (p : Parameters A) {C₀ D CL εL : ℝ}
    (hC : 1 ≤ C₀) (hD : 1 ≤ D) (hL : 1 ≤ CL) (he : 0 < εL) :
    ∃ a : Choices p, a.C₀ = C₀ ∧ a.D = D ∧ a.CL = CL ∧ a.εL = εL := by
  obtain ⟨d,h⟩ := Dyadic.exists_for Heat.Bands.Cutoff.standard
  exact ⟨⟨d,h,C₀,D,CL,εL,hC,hD,hL,he⟩,rfl,rfl,rfl,rfl⟩

theorem planar (x : Plane) :
    a.dyadic.cutoff.χF x = Real.smoothTransition ((4 - ‖x‖^2)/3) := by
  rw [a.standard]
  rfl

theorem cutoffs :
    ContDiff ℝ ∞ a.dyadic.cutoff.χF ∧
    (∀ x y, ‖x‖ ≤ ‖y‖ → a.dyadic.cutoff.χF y ≤ a.dyadic.cutoff.χF x) ∧
    (∀ x, ‖x‖ ≤ 1 → a.dyadic.cutoff.χF x = 1) ∧
    (∀ x, 2 ≤ ‖x‖ → a.dyadic.cutoff.χF x = 0) ∧
    (∀ x, a.dyadic.cutoff.χF x = a.dyadic.cutoff.χ ‖x‖) ∧
    ContDiff ℝ ∞ a.dyadic.cutoff.χ ∧ AntitoneOn a.dyadic.cutoff.χ (Ici 0) :=
  ⟨a.dyadic.cutoff.smooth,a.dyadic.cutoff.radial,a.dyadic.cutoff.one,a.dyadic.cutoff.zero,
    a.dyadic.cutoff.radial_eq,a.dyadic.cutoff.profile,a.dyadic.cutoff.antitone⟩

end Choices

/-- Only the cutoff datum requires positive size. A selected strip
itself also permits the affine zero-size case. -/
abbrev Datum (p : Parameters A) := {D : CutoffInput p // 0 < D.d.η.toReal}

theorem size (D : Datum p) : D.val.d.η.toReal ∈ Ioc (0:ℝ) p.η₁ :=
  ⟨D.property,D.val.small_real⟩

structure Spatial where
  φ : Ambient → ℝ
  smooth : ContDiff ℝ ∞ φ
  range : ∀ x, φ x ∈ Icc (0:ℝ) 1
  one : ∀ x, ‖x‖ ≤ 5/4 → φ x = 1
  zero : ∀ x, 3/2 ≤ ‖x‖ → φ x = 0

namespace Spatial

def standard : Spatial := by
  obtain ⟨hs,_,_,_,hp⟩ := radial_cutoff (V := Ambient)
    (show (0:ℝ) < 5/4 by norm_num) (show (5:ℝ)/4 < 3/2 by norm_num)
  exact ⟨radialCutoff (5/4) (3/2),hs,fun x => (hp x).1,fun x => (hp x).2.1,fun x => (hp x).2.2⟩

theorem support (a : Spatial) : tsupport a.φ ⊆ closedBall 0 (3/2) :=
  closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr
    (le_of_not_gt fun h => hx (a.zero x h.le))) isClosed_closedBall

theorem compact (a : Spatial) : HasCompactSupport a.φ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) a.support

end Spatial
end Curvature.Initial.CutoffData
