import Curvature.Optical.Planar.Bands.Heat

/-!
# The heat operator is independent of the comparison constant

For `st:a16-sharp:main`, keep the metric and frame fixed while
changing the numerical bounds attached to a leaf. They do not
enter the heat operator on the unweighted list.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp.Frame (Leaf)
open Heat (Profiles)
open Heat.Parameter (Lists)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000

variable {r : ℕ}

private theorem same_operator {K L : ℝ} (P : Leaf K) (Q : Leaf L) (hg : P.P.g = Q.P.g)
    (he : P.e = Q.e) (a : Heat.Symbol) (x : Lists r) :
    Heat.Parameter.op P r a x = Heat.Parameter.op Q r a x := by
  rcases P with ⟨⟨_,g,_,_,_⟩,b,_,_,_⟩
  rcases Q with ⟨⟨_,g',_,_,_⟩,b',_,_,_⟩
  change g = g' at hg
  change b = b' at he
  subst g' b'
  rfl

theorem read_heat {K L : ℝ} (P : Leaf K) (Q : Leaf L) (hg : P.P.g = Q.P.g)
    (he : P.e = Q.e) (p : Profiles) (j : ℕ) {u : P.Pivot r} {v : Lists r}
    (hu : P.read r u = v) :
    P.read r (Sharp.Bands.heat P p j u) = Heat.Parameter.op Q r (p.h j) v := by
  rw [Sharp.Bands.heat_eq,Sharp.Bands.read_op,hu]
  exact same_operator P Q hg he _ _

end Curvature.Optical.Bootstrap.SharpEstimate
