import Curvature.Exterior.Column.Ambient
import Curvature.Exterior.Column.Identities.Curvature
import Curvature.Exterior.Column.Identities.Forms

/-!
# Ambient physical-column identities

For `st:fd094-1:comparison`, use the same extended normal metric
for the Ricci identity, acceleration, slice metric and signed
second form. All identifications include both time faces.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X Sym point)
open Einstein.BottomConstraints (NormalExtension domain Data second)

attribute [local instance] charts leafManifold

variable {S t : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ)

theorem metric_eq (_d : Data S univ n g) (ht : t ∈ Icc 0 S) :
    (param A ha).metric t = RicciCoordinates.field (fun x => (g (point t x)).val) :=
  Identities.metric A ha (param A ha) ht

theorem second_eq (d : Data S univ n g) (ht : t ∈ Icc 0 S) :
    (param A ha).second (space A ha) t =
      RicciCoordinates.field (fun x => second (domain S univ) n g (point t x)) :=
  Identities.second A ha (param A ha) (space A ha) (normal_eq A ha) d ht

end Curvature.Exterior.Column
