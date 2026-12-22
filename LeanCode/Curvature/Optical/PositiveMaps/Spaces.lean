import Curvature.Einstein.Basic
import Curvature.Angular.Sphere
import Curvature.Parabolic.GraphSetting.Coordinates
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Square-sum spaces for the normalization maps

For `st:fd094-2:positive-maps` use the Frobenius length of
the symmetric matrix and the Euclidean norms in each product.
-/

open Filter Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PositiveMaps
open Angular (Space)
open Einstein (Mat Sym symm)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


abbrev Input := WithLp 2 (Sym 3 × WithLp 2 (ℝ × Space))
abbrev Output := WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (Space × ℝ))

def pack (A : Sym 3) (l : ℝ) (P : Space) : Input :=
  WithLp.toLp 2 (A,WithLp.toLp 2 (l,P))

def A (z : Input) := z.fst
def l (z : Input) := z.snd.fst
def P (z : Input) := z.snd.snd

def out (a b : ℝ) (v : Space) (d : ℝ) : Output :=
  WithLp.toLp 2 (WithLp.toLp 2 (a,b),WithLp.toLp 2 (v,d))

theorem input_sq (z : Input) : ‖z‖^2 = ‖A z‖^2 + (‖l z‖^2 + ‖P z‖^2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 z.snd]
  rfl

theorem output_sq (a b : ℝ) (v : Space) (d : ℝ) :
    ‖out a b v d‖^2 = (‖a‖^2 + ‖b‖^2) + (‖v‖^2 + ‖d‖^2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 (out a b v d).fst,
    WithLp.prod_norm_sq_eq_of_L2 (out a b v d).snd]
  rfl

def operator : Mat 3 →L[ℝ] Space →L[ℝ] Space :=
  ((LinearMap.toContinuousLinearMap.trans
    (LinearEquiv.refl ℝ (Space →L[ℝ] Space))).comp
      Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap

theorem A_smooth : ContDiff ℝ ∞ A :=
  (WithLp.fstL 2 ℝ (Sym 3) (WithLp 2 (ℝ × Space))).contDiff

theorem matrix_smooth : ContDiff ℝ ∞ (fun z => (A z).val) :=
  (selfAdjoint.submodule ℝ (Mat 3)).subtypeL.contDiff.comp A_smooth

theorem l_smooth : ContDiff ℝ ∞ l :=
  (WithLp.fstL 2 ℝ ℝ Space).contDiff.comp
    (WithLp.sndL 2 ℝ (Sym 3) (WithLp 2 (ℝ × Space))).contDiff

theorem P_smooth : ContDiff ℝ ∞ P :=
  (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp
    (WithLp.sndL 2 ℝ (Sym 3) (WithLp 2 (ℝ × Space))).contDiff

end Curvature.Optical.PositiveMaps
