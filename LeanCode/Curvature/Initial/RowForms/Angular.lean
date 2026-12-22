import Curvature.Initial.RowForms.Bound
import Curvature.Initial.RowRegular.Geometry
import Curvature.Initial.AngularIncrement

/-!
# Angular increments of the second form, including spatial derivatives

Extract the desired two covariant slots and the unit angular
direction from the array in (G3). The extracting functional
is fixed as x varies. Apply the angular increment estimate to
both the scalar coordinate and its whole Cartesian gradient.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowForms
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Sobolev (classicalGradient Gradient axis)
open DiagonalCaps (H1real)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open AngularIncrement (angular)
open CapArea (frame)
open RowRegular (theta_smooth theta_exterior theta_compact dTheta_smooth)
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

abbrev Array := EuclideanSpace ℝ (Fin 2 × Fin 3 × Fin 3)

def extract {w : Sphere} (e : planeAt w) (i j : Fin 3) : Array →L[ℝ] ℝ :=
  ∑ l, (frame w).repr e l • EuclideanSpace.proj (𝕜 := ℝ) (l,i,j)

theorem extract_bound {w : Sphere} {e : planeAt w} (he : ‖e‖ = 1) (i j : Fin 3) (A : Array) :
    ‖extract e i j A‖ ≤ 2 * ‖A‖ := by
  rw [extract,sum_apply]
  refine (norm_sum_le ..).trans ?_
  have hi (l : Fin 2) :
      ‖((frame w).repr e l • EuclideanSpace.proj (𝕜 := ℝ) (l,i,j)) A‖ ≤ ‖A‖ := by
    rw [smul_apply,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((PiLp.norm_apply_le _ l).trans_eq (((frame w).repr.norm_map e).trans he))).trans
        (PiLp.norm_apply_le A (l,i,j))
  exact (Finset.sum_le_sum (s := Finset.univ) fun l _ => hi l).trans_eq (by simp)

theorem extract_gradient {w : Sphere} {e : planeAt w} (he : ‖e‖ = 1) (i j : Fin 3)
    {A : Space → Array} (hs : ContDiff ℝ ∞ A) (x : Space) :
    ‖classicalGradient (extract e i j ∘ A) x‖ ≤ 2 * ‖classicalGradient A x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq,mul_pow,Sobolev.gradient_norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖fderiv ℝ (extract e i j ∘ A) x (axis k)‖ ≤ _
  rw [((extract e i j).hasFDerivAt.comp x
    (hs.differentiable (by simp) x).hasFDerivAt).fderiv]
  exact extract_bound he i j _

variable (P : Pair) (w : Sphere)
local notation "ε" => P.ε
local notation "C" => P.C₁
local notation "ν" => P.pair.left.center
local notation "d₀" => P.d
local notation "h₀" => P.caps.scale
local notation "T" => P.G.theta


def joint (i j : Fin 3) (z : Space × Sphere) := P.G.theta z.2 z.1 (axis i) (axis j)
def entry (i j : Fin 3) (x : Space) := T w x (axis i) (axis j)

theorem smooth (i j : Fin 3) : ContDiff ℝ ∞ (entry P w i j) :=
  ((theta_smooth P i j).comp (contMDiff_id.prodMk contMDiff_const)).contDiff

theorem extract_eq (e : planeAt w) (i j : Fin 3) :
    angular (joint P i j) w e = extract e i j ∘ P.G.dTheta w := by
  funext x
  let L : planeAt w →L[ℝ] ℝ := Coercivity.angularD (fun z => T z x (axis i) (axis j)) w
  have he := congrArg L ((frame w).sum_repr e)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [Function.comp_apply,extract,sum_apply]
  exact he.symm

theorem dTheta_compact : HasCompactSupport (P.G.dTheta w) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) P.G.R₀) ?_
  intro x hx
  refine mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx ?_)
  apply PiLp.ext
  rintro ⟨l,i,j⟩
  have he : (fun z => T z x (axis i) (axis j)) = fun _ => 0 := by
    funext z
    rw [theta_exterior P z x h,zero_apply,zero_apply]
  change AngularChain.d (fun z => T z x (axis i) (axis j)) w (frame w l) = 0
  simp [he,AngularChain.d,Function.comp_def]

theorem dTheta_bounds :
    eLpNorm (P.G.dTheta w) 2 volume ≤ ENNReal.ofReal (C * ε) ∧
    eLpNorm (classicalGradient (P.G.dTheta w)) 2 volume ≤ ENNReal.ofReal (C * ε) := by
  have hs := (dTheta_smooth P w).of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))
  have hc := dTheta_compact P w
  have hh := SelectedCartesian.h1_lower hs (hs.continuous.memLp_of_hasCompactSupport hc)
    (Sobolev.classicalGradient_memLp hs hc 2)
  exact ⟨hh.1.trans (le_add_self.trans (P.g3 w)),hh.2.trans (le_add_self.trans (P.g3 w))⟩

theorem angular_bound (e : planeAt w) (he : ‖e‖ = 1) (i j : Fin 3) :
    Bound (angular (joint P i j) w e) (2 * C * ε) := by
  rw [extract_eq]
  have hs := dTheta_smooth P w
  have hc := dTheta_compact P w
  have hp := P.C₁_ge
  have hε := P.ε_pos
  refine ⟨(extract e i j).contDiff.comp hs,hc.comp_left (map_zero _),by positivity,?_,?_⟩
  · rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x =>
      extract_bound he i j (P.G.dTheta w x)) 2).trans (mul_le_mul_right (dTheta_bounds P w).1 _)
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x =>
    extract_gradient he i j hs x) 2).trans (mul_le_mul_right (dTheta_bounds P w).2 _)

theorem difference (z : Sphere) (i j : Fin 3) :
    Bound (entry P w i j - entry P z i j) (π * C * ε * ‖w.val - z.val‖) := by
  have hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ (joint P i j) := theta_smooth P i j
  have hp := P.C₁_ge
  have hε := P.ε_pos
  have hn : 0 ≤ 2 * C * ε := by positivity
  have hb (w : Sphere) (e : planeAt w) (he : ‖e‖ = 1) := angular_bound P w e he i j
  refine ⟨(smooth P w i j).sub (smooth P z i j),(theta_compact P w i j).sub
    (theta_compact P z i j),by positivity,?_,?_⟩
  · exact (AngularIncrement.increment hs hn (fun w e he => (hb w e he).value) z w).trans_eq
      (by congr 1; ring)
  rw [partial_sub (smooth P w i j) (smooth P z i j)]
  exact (AngularIncrement.gradient_increment hs hn (fun w e he => (hb w e he).gradient) z w).trans_eq
    (by congr 1; ring)

end Curvature.Initial.RowForms
