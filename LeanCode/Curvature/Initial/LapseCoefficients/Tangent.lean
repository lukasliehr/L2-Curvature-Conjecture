import Curvature.Initial.LapseCoefficients.Cost
import Curvature.Initial.NormalLapseEstimate.Basic
import Curvature.Initial.LapseBridge.Basic
import Curvature.Initial.LapseRecovery.Vector
import Curvature.Initial.FirstOrder.Tensor.Direction
import Curvature.Initial.ConnectionTrace

/-!
# Tangential differential of the lapse and its normal derivative

Use within-differentials on the original prefix. Restricting them
to a fixed spatial slice gives ordinary derivatives on the entire
plane, even at either time endpoint.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseCoefficients
open Parabolic.Graph (Field Label Ambient Plane Φ X slope speed)
open Continuity (times box gradLength tangentLength thetaExt)
open SpatialBounds (partialLength vLength DqLength thetaSize)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open IncomingMultipliers (State)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open BranchEnergy (spatial)
open NormalLapseEstimate (W)
open Parabolic.Graph (q horizontal)
open Continuity (length projection scalarGrad)
open FirstOrder.Tensor (test_sq form_sq)
open LapseBridge (p)

theorem musical {G : Mat 3} (hp : G.PosDef) (L : Ambient →L[ℝ] ℝ) (v : Ambient) :
    form G (euclideanOperator G⁻¹ (WithLp.toLp 2 fun j => L (axis j))) v = L v := by
  rw [RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian),
    Parabolic.Graph.form_inner,← euclideanOperator_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),euclideanOperator_one]
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  conv_rhs => rw [← Sobolev.sum_coord_axis v]
  simp only [sum_inner,real_inner_smul_left,map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [axis,EuclideanSpace.inner_single_left]

theorem spatial_formula {b : ℝ} {g : Field} {f dt : Label → ℝ}
    (P : Continuity.Prefix b f dt) (hg : ∀ x, (g x).PosDef) {s : ℝ} (hs : s ∈ times b)
    {y : Plane} {F : Label → ℝ} (hf : DifferentiableWithinAt ℝ F (box P.cap) (s,y))
    (i : Fin 2) : spatial i (fun z => F (s,z)) y =
      form (g (Φ f (s,y))) (scalarGrad P.cap g f dt F (s,y)) (X (slope f (s,y)) i) := by
  let L : Ambient →L[ℝ] Label :=
    ((dt (s,y))⁻¹ • innerSL ℝ (q (slope f (s,y)))).prod horizontal
  let T := fderivWithin ℝ F (box P.cap) (s,y)
  have hm : MapsTo (fun z => (s,z)) univ (box P.cap) :=
    fun z _ => Continuity.box_mono P.le_cap (show (s,z) ∈ box b from ⟨hs,trivial⟩)
  have ht := ((hf.hasFDerivWithinAt.comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y).hasFDerivWithinAt hm).hasFDerivAt univ_mem).fderiv
  have he : L (X (slope f (s,y)) i) = (0,axis i) := by
    change ((dt (s,y))⁻¹ * ⟪q (slope f (s,y)),X (slope f (s,y)) i⟫,
      horizontal (X (slope f (s,y)) i)) = _
    rw [Parabolic.Graph.q_X,mul_zero,X,Parabolic.Graph.horizontal_point]
  refine Eq.trans (b := T (0,axis i)) (DFunLike.congr_fun ht _) ?_
  rw [← he]
  exact (musical (hg _) (T.comp L) _).symm

theorem form_le {G : Mat 3} (hp : G.PosDef) (v z : Ambient) :
    |form G v z| ≤ length G v * length G z := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,mul_comm]
  refine (test_sq hp z (form G v).toLinearMap).trans_eq ?_
  have he (x : Ambient) : length G x ^ 2 = form G x x := by
    rw [length,Real.sq_sqrt]
    by_cases hz : x = 0
    · simp [hz]
    exact (Parabolic.Graph.form_positive hp hz).le
  erw [he z,he v]
  exact congrArg (form G z z * ·) (Eq.trans (Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian)
      v (Continuity.frame G i))) (form_sq hp v))

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "ω" => W c' g' f' dt'
variable {s : ℝ} (hs : s ∈ times b) (y : Plane)

include H hs

theorem X_length (i : Fin 2) :
    length (g' (Φ f' (s,y))) (X (slope f' (s,y)) i) ≤ 2 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, (ConnectionTrace.tangent_sq
    (H.measures.bounds _) (H.slope (s,y) ⟨hs,trivial⟩) i).trans_eq (by norm_num)⟩

theorem speed_eq : speed (LapseBridge.f H) (s,y) = dt' (s,y) :=
  GraphExtension.extended_speed u H.flat (LapseBridge.chart H).prepared
    ⟨hs.1,(WithTop.coe_le_coe.mpr hs.2).trans_lt H.before⟩ y

theorem lapse_eq : LapseBridge.a H s y = Continuity.a g' f' dt' (s,y) := by
  rw [LapseBridge.a,Continuity.a,speed_eq H hs,Parabolic.Graph.weight,
    LapseBridge.f,GraphExtension.Phi_at hs.1,GraphExtension.slope_at hs.1]
  rfl

theorem spatial_a_eq (i : Fin 2) :
    spatial i (LapseBridge.a H s) y = SpatialBounds.v c' g' f' dt' (s,y) (X (slope f' (s,y)) i) := by
  rw [funext (lapse_eq H hs)]
  have hd := (H.prefix.smooth_a H.measures.metric H.measures.definite).differentiableOn
    (by simp) _ (Continuity.box_mono H.prefix.le_cap (show (s,y) ∈ box b from ⟨hs,trivial⟩))
  rw [spatial_formula H.prefix H.measures.definite hs hd,SpatialBounds.v,SpatialBounds.vSharp,
    map_sub,sub_apply,map_smul,smul_apply,Parabolic.Graph.normal,Parabolic.Graph.form_N_X
      (H.measures.definite _),smul_zero,sub_zero]
  rfl

theorem spatial_p_eq (i : Fin 2) :
    spatial i (p H s) y = SpatialBounds.Dq c' g' f' dt' (s,y) (X (slope f' (s,y)) i) := by
  rw [funext (LapseBridge.p_eq H hs)]
  have hd := (LapseRecovery.Na_within (LapseBridge.chart H) H.prefix
    (show (s,y) ∈ box b from ⟨hs,trivial⟩)).differentiableWithinAt (by simp)
  rw [spatial_formula H.prefix H.measures.definite hs hd,SpatialBounds.Dq,projection,
    map_sub,sub_apply,map_smul,smul_apply,Parabolic.Graph.normal,Parabolic.Graph.form_N_X
      (H.measures.definite _),smul_zero,sub_zero]

theorem spatial_p (i : Fin 2) :
    |spatial i (p H s) y| ≤ 2 * DqLength c' g' f' dt' (s,y) := by
  rw [spatial_p_eq H hs,SpatialBounds.Dq,mul_comm]
  exact (form_le (H.measures.definite _) _ _).trans
    (mul_le_mul_of_nonneg_left (X_length H hs y i) (Real.sqrt_nonneg _))

theorem spatial_a (i : Fin 2) :
    |spatial i (LapseBridge.a H s) y| ≤ 2 * vLength c' g' f' dt' (s,y) := by
  rw [spatial_a_eq H hs,SpatialBounds.v,mul_comm]
  exact (form_le (H.measures.definite _) _ _).trans
    (mul_le_mul_of_nonneg_left (X_length H hs y i) (Real.sqrt_nonneg _))

end Curvature.Initial.LapseCoefficients
