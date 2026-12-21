import Curvature.Weighted.Anchored.Solve
import Curvature.Weighted.Anchored.Primitive
import Curvature.Weighted.Anchored.Regularity
import Curvature.Weighted.Euclidean
import Curvature.Harmonic.Finish.Flux

/-!
# Scalar potentials of the three solved columns

Use the central-weight inverse, recover both distributional
first-order identities and bootstrap the curl-free column. Agreement
almost everywhere transfers the weighted estimate to the smooth
representative, which is the gradient of a global potential.

See `st:fd204-1:anchored-correction`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Anchored

open Sobolev (axis)
open RicciCoordinates (Mat)
open Extension.Ball.Density (D₁)

variable {q : X → Mat 3} (hq : ContDiff ℝ ∞ q) (hs : ∀ x, (q x).IsSymm)
    (hp : MemA (q-1)) (ht : size (q-1) ≤ τ)

include hp ht in
theorem weak_column (i : Fin 3) :
    ∃ U : X → X, MemA U ∧ size U ≤ 2 * 18 * size (q-1) ∧ CurlFree U ∧
      NoDiv (fun x => euclideanOperator (q x) (axis i + U x)) := by
  obtain ⟨u,z,hu,hz,he⟩ := solve Euclidean.inverse Euclidean.inverse_bound hp ht i
  have hw := weak_equation (L := Euclidean.inverse) Euclidean.inverse_eq hz
  have hm := Hs.mem u
  have hn := Hs.mem z
  have hh : LocallyIntegrable (Hs.repr u + Hs.repr z) :=
    locallyIntegrableOn_univ.mp (hm.add hn).1.localL2.locallyIntegrable
  refine ⟨Hs.repr u,hm,(Hs.norm_eq u).symm.trans_le hu,hw.curl hm,?_⟩
  apply ((hw.noDiv hm hn).add_constant hh (axis i)).congr
  filter_upwards [he] with x hx
  rw [Pi.add_apply,hx,Pi.sub_apply,Pi.one_apply,Harmonic.Finish.Energy.matrix_sub_one]
  abel

include hq hs hp ht

theorem smooth_column (i : Fin 3) :
    ∃ U : X → X, ContDiff ℝ ∞ U ∧ MemA U ∧ size U ≤ 2 * 18 * size (q-1) ∧
      (∀ a b x, fderiv ℝ U x (axis a) b = fderiv ℝ U x (axis b) a) ∧
      NoDiv (fun x => euclideanOperator (q x) (axis i + U x)) := by
  obtain ⟨U,hm,hb,hc,hd⟩ := weak_column hp ht i
  have he : ∀ x, ‖q x - 1‖ ≤ 1/2 := elliptic hp ht (hq.continuous.sub continuous_const)
  obtain ⟨W,hw,ha⟩ := regularity hq hs he hm.1 hc hd
  refine ⟨W,hw,hm.congr (ae_restrict_of_ae ha.symm),(size_congr hm ha.symm).symm.trans_le hb,
    classical_curl hm hc hw ha,hd.congr ?_⟩
  filter_upwards [ha] with x hx
  rw [hx]

theorem potential (i : Fin 3) :
    ∃ v : X → ℝ, ContDiff ℝ ∞ v ∧ MemA (D₁ v) ∧
      size (D₁ v) ≤ 2 * 18 * size (q-1) ∧ Harmonic.Finish.Column q i v := by
  obtain ⟨U,hu,hm,hb,hc,hd⟩ := smooth_column hq hs hp ht i
  obtain ⟨v,hv,he⟩ := primitive hu hc
  refine ⟨v,hv,?_,?_,?_⟩
  · rwa [he]
  · rwa [he]
  · unfold Harmonic.Finish.Column
    rw [he]
    exact hd.classical (Harmonic.Finish.action_smooth hq (contDiff_const.add hu))

end Curvature.Weighted.Anchored
