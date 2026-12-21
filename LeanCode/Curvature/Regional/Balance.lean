import Curvature.Regional.Balance.Bounds
import Curvature.Regional.Balance.Phase

/-!
# Full-face balance on a registered graph region

Lemma 120.15 (st:a20-low-transfer-masks:balance). Coordinate
integrals on the closed traces are identified with restrictions
of the full leaf and face measures of the reference development.
The same bulk bound is used for every cutoff time and every optical
level. Masked and completed restrictions are covered by
`Balance.Bounds.mask` and `Balance.Bounds.portion`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Registration
open Bel (Region)
open Extension.Classical (Choices Setup ReferenceData)
open Angular (Sphere)
variable {terminal : Bool}
    {c : Choices} {s : Setup c} {d : ReferenceData s} {C η : ℝ}
    (Z : ReferenceSlab d terminal C η) {B : Region}

theorem Balance.Chart.face_density {R : UnitSlab terminal} (A : Balance.Chart R B)
    (P : UnitPhase R) (θ : Sphere) (v : ℝ) :
    (A.phase P θ).flux v B.omega = 1/4 * (faceNorm P (R.C.metric.jetTensor 0) A.D θ v).toReal ^ 2 :=
  A.face_density_of_map P θ v (A.phase_map P θ v)

theorem balance (A : Balance.Chart Z.R B) (hsmall : C * η ≤ 1/2) : Balance.Bounds Z A := by
  obtain ⟨he,hf⟩ := ENNReal.add_lt_top.mp (Balance.finite Z A)
  exact ⟨(Bel.Comparison.integrable B).1,Bel.Comparison.initial_nonneg B,he,hf,
    Balance.time_bound Z A hsmall,
    Balance.optical_bound Z A hsmall (fun _ θ v => A.face_density _ θ v)⟩

end Curvature.Regional
