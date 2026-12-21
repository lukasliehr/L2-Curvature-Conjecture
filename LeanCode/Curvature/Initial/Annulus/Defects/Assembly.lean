import Curvature.Initial.Annulus.Defects.Sign
import Curvature.Initial.Annulus.Defects.Size
import Curvature.Initial.Annulus.Preparation.Support

/-!
# Physical and auxiliary data in the same chart

The assembly of Theorem 46.6 (`st:initial-defects:normalized-data:theorem`).
The metric, second form, sign reversal, and each higher bound refer to
the same extension branch. The two unweighted and three geometric
sizes in the low bound are the same ones used for preparation.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Defects

open Extension.Classical (X Sym eSym Choices Setup Matrix3 matrixField metricTrace classicalPartial
  scalarCurvature normKsq)
open Extension.Radial (partial₁)
open Atoms.NormalizedWeights (scaleH scaleK)

variable {c : Choices} {S : Setup c} {p : Parameters S}

def comparison (g : X → Matrix3) : Prop :=
  ∀ x v : X, (1/2:ℝ) * ‖v‖^2 ≤ RicciCoordinates.form (g x) v v ∧
    RicciCoordinates.form (g x) v v ≤ 2 * ‖v‖^2

structure Conclusion (D : CutoffInput p) (C : ℝ) (T : ℕ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ D.h ∧ ContDiff ℝ ∞ D.l ∧ ContDiff ℝ ∞ D.g ∧ ContDiff ℝ ∞ D.k
  pullback : ((4:ℝ)^2)⁻¹ • Dilation.pullback 4 D.g₀ = D.h ∧
    (4:ℝ)⁻¹ • Dilation.pullback 4 D.k₀ = D.l
  physical : ∀ x, metricTrace D.h D.l x = 0 ∧
    Extension.Classical.divergence partial₁ D.h D.l x = 0 ∧
    scalarCurvature partial₁ D.h x = normKsq D.h D.l x
  tame : ∀ w, 2 ≤ w →
    let size := Physical.sum w (scaleH D.w.g) (scaleK 1 D.w.k)
    Physical.input D.d w < ⊤ ∧ size < ⊤ ∧ size ≤ ENNReal.ofReal (T w) * Physical.input D.d w
  sign : D.reversed.h = D.h ∧ D.reversed.g = D.g ∧ D.reversed.l = -D.l ∧ D.reversed.k = -D.k
  elliptic : comparison D.h ∧ comparison D.g
  trace_zero : ∀ x, metricTrace D.g D.k x = 0
  core : ∀ x, ‖x‖ ≤ 3/4 → D.g x = D.h x ∧ D.k x = D.l x
  outer : ∀ x, 1 ≤ ‖x‖ → D.g x = 1 ∧ D.k x = 0
  low : total D.h D.g D.k ≤ ENNReal.ofReal (C * D.d.η.toReal)
  finite : total D.h D.g D.k < ⊤
  derivatives : ∀ m : ℕ, ∃ B : ℝ, ∀ α : Weighted.JetIndex m, ∀ x : X,
    ‖classicalPartial α.val D.g x‖ + ‖classicalPartial α.val D.k x‖ ≤ B
  supports : tsupport (E D.g D.k) ∪ tsupport (J D.g D.k) ⊆ shell
  defects : defectNorm D.g D.k ≤ ENNReal.ofReal (C * D.d.η.toReal)

theorem Conclusion.preparation {D : CutoffInput p} {C : ℝ} {T : ℕ → ℝ}
    (h : Conclusion D C T) :
    Preparation.low D.g D.k ≤ ENNReal.ofReal (C * D.d.η.toReal) := by
  refine le_trans ?_ h.low
  unfold total Preparation.low cartesianNorm
  exact add_le_add (add_le_add le_add_self le_self_add) le_rfl

theorem assembly {D : CutoffInput p} {CD CH : ℝ} {L : ℕ → ℝ} (hH : 1 ≤ CH)
    (H : Auxiliary.Result CD CH D.d.η.toReal L D.h D.l D.g D.k) :
    Conclusion D (constant p CD CH) (Physical.constant p.W.T) := by
  have hb := total_bound D hH H
  refine ⟨⟨D.physical_smooth.1,D.physical_smooth.2,D.smooth_metric,D.smooth_second⟩,
    ?_,?_,?_,D.sign,⟨?_,H.elliptic.bounds⟩,H.trace_zero,H.core,H.exterior_closed,hb,
    hb.trans_lt ENNReal.ofReal_lt_top,bounded_derivatives H.data,Preparation.support H,?_⟩
  · rw [D.h_eq,D.l_eq]
    exact Physical.pullback D.w.g D.w.k
  · rw [D.h_eq,D.l_eq]
    exact D.physical.constrained
  · intro w hw
    exact ⟨(D.physical.tame w hw).2.1,D.physical.finite w,(D.physical.tame w hw).2.2⟩
  · intro x v
    rw [D.h_eq,Parabolic.Graph.form_dot]
    exact ⟨(D.physical.elliptic x v).1,(D.physical.elliptic x v).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ)/2 ≤ 2) (sq_nonneg _))⟩
  · exact H.defect.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) ENNReal.toReal_nonneg))

end Curvature.Initial.Annulus.Defects
