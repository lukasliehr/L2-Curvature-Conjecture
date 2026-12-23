import Curvature.Optical.NormalData.Basic
import Curvature.Optical.PreparedInitial.Seed

/-!
# Agreement of the initial phases

Proposition `st:a16-optical-cap:cauchy`. Uniqueness of the incoming graph
identifies the cutoffs of all charts on the same auxiliary pair, for any
bound certifying the pair and any horizontal basis. The two ordered phases
of the reflected seed recover the seed and its reflection.
-/

open Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

set_option backward.isDefEq.respectTransparency false

open Initial
open Parabolic.Graph (Ambient)
open RicciCoordinates (Mat)
open Angular (Sphere)
open Annulus (CutoffInput Parameters)
open StripSelection (Frame)
open Inversion (Seed)
open Sobolev (axis)
open PreparedInitial.Seed (Choices)
open NormalData (Sign signed plus minus)

/-- The phase `V(x,ω) = -U(x,-ω)`. -/
def reflected (U : Seed) : Seed := fun z => -U (z.1,-z.2)

theorem signed_formula (V : Seed) (σ : Sign) (x : Ambient) (w : Sphere) :
    signed V σ (x,w) = σ.val * V (x,if σ.val = 1 then w else -w) := by
  rcases NormalData.signs σ with rfl | rfl
  · rw [NormalData.signed_plus]
    norm_num [plus]
  · rw [NormalData.signed_minus]
    norm_num [minus]

/-- The ordered phases of the reflected seed. -/
theorem ordered_phases (U : Seed) :
    signed (reflected U) plus = reflected U ∧ signed (reflected U) minus = U := by
  refine ⟨NormalData.signed_plus _,?_⟩
  rw [NormalData.signed_minus]
  funext ⟨x,w⟩
  simp only [reflected,neg_neg]

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- A cap seed is the cutoff of every incoming chart for its auxiliary pair.
The certificate and the basis of the chart are arbitrary. The values at size
zero are affine, and the ordered phases of the reflection are fixed. -/
theorem cauchy (P : Choices p) (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
    (B : Frame) :
    (∀ (hp : 0 < D.d.η.toReal) (w : Sphere),
      (∀ G : CutoffData.Chart (p := p) ⟨D,hp⟩ w,
        G.U P.spatial = fun x => P.U D hs B (x,w)) ∧
      ∀ C, Continuity.Prepared C D.d.η.toReal D.g D.k → ∀ Q : Mat 3, Qᵀ * Q = 1 →
        euclideanOperator Q (axis 2) = w.val →
          ∃ G : CutoffData.Chart (p := p) ⟨D,hp⟩ w, G.C = C ∧ G.Q = Q) ∧
    (∀ B' : Frame, P.U D hs B' = P.U D hs B) ∧
    (D.d.η.toReal = 0 → ∀ x w, P.U D hs B (x,w) = ⟪x,w.val⟫) ∧
    signed (reflected (P.U D hs B)) plus = reflected (P.U D hs B) ∧
    signed (reflected (P.U D hs B)) minus = P.U D hs B := by
  refine ⟨fun hp w => ⟨P.chart_agreement D hs B hp w,fun C hC Q hQ hw =>
    CutoffData.Chart.exists_chart (D := ⟨D,hp⟩) hC hQ hw⟩,
    fun B' => P.independent D hs B' B,fun hz x w => ?_,ordered_phases _⟩
  rw [(P.affine D hs B hz).2]
  rfl

end Curvature.Optical.InitialCap
