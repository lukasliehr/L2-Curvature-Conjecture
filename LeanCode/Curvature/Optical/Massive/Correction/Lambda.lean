import Curvature.Optical.Massive.Rows
import Curvature.Optical.Massive.Commutator.Geometry
import Curvature.Optical.Massive.FaceTraces.Tensor

/-!
# Rotation endomorphism for the corrected inverse

For `st:a16-massive:correction`, the trace-free entries rotate with
twice the angular speed of the covector entries. Rotating the two
output slots and applying the original rotation therefore costs at
most two, and on a simple tensor gives exactly the signed term in
the connection commutator.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction

open Sharp (X)
open Sobolev (Gradient)
open CutTrace (Base)

set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 550000

theorem norm₂ (u : W₂) :
    ‖u‖^2 = 2 * (‖u.ofLp.1.val ![0,0]‖^2 + ‖u.ofLp.1.val ![0,1]‖^2) +
      ‖u.ofLp.2 0‖^2 + ‖u.ofLp.2 1‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪u,u⟫_ℂ).re = _
  rw [pair₂_entries]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,two_mul,Complex.add_re,Complex.ofReal_re]

theorem rotation₂_bound : ‖block₂.S‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm₂,mul_pow,norm₂,S₂_diag,S₂_off,S₂_first,S₂_second]
  simp only [norm_mul,norm_neg,Complex.norm_ofNat]
  nlinarith only [sq_nonneg ‖u.ofLp.2 0‖,sq_nonneg ‖u.ofLp.2 1‖]

theorem rotation₁_bound : ‖block₁.S‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  have he : ‖turnCovector u.ofLp.2‖ = ‖u.ofLp.2‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Fin.sum_univ_two,
      (turnCovector_entries _).1,(turnCovector_entries _).2,norm_neg,add_comm]
  apply le_of_sq_le_sq _ (by positivity)
  change ‖rotation₁ u‖^2 ≤ _
  rw [WithLp.prod_norm_sq_eq_of_L2,rotation₁_apply]
  change ‖(0 : ScalarPair)‖^2 + ‖turnCovector u.ofLp.2‖^2 ≤ _
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,he]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((WithLp.norm_snd_le _ u).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))) _

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (D : Block W)

def Λ : Gradient 2 W →L[ℂ] Gradient 2 W :=
  LinearMap.toContinuousLinearMap {
    toFun Y := WithLp.toLp 2 ![D.S (Y 1), -D.S (Y 0)]
    map_add' u v := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [add_comm]
    map_smul' c u := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [smul_neg] }

theorem Λ_zero (u : Gradient 2 W) : Λ D u 0 = D.S (u 1) := rfl
theorem Λ_one (u : Gradient 2 W) : Λ D u 1 = -D.S (u 0) := rfl

theorem Λ_norm : ‖Λ D‖ ≤ ‖D.S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two,Fin.sum_univ_two,Λ_zero,Λ_one,norm_neg,mul_add,add_comm]
  exact add_le_add (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (D.S.le_opNorm _) _)
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (D.S.le_opNorm _) _)

theorem Λ_bound : ‖Λ block₁‖ ≤ 2 ∧ ‖Λ block₂‖ ≤ 2 :=
  ⟨(Λ_norm block₁).trans rotation₁_bound,(Λ_norm block₂).trans rotation₂_bound⟩

def b (z : X) (w : W) : Gradient 2 W := Λ D (Block.insert z w)

theorem b_apply (z : X) (w : W) (i : Fin 2) :
    b D z w i = ((if i = 0 then z 1 else 0) - (if i = 1 then z 0 else 0)) • D.S w := by
  fin_cases i <;> simp [b,Λ_zero,Λ_one,Block.insert_apply,D.S.map_smul_of_tower]

theorem b_bound (z : X) (w : W) : ‖b D z w‖ ≤ ‖D.S‖ * (‖z‖ * ‖w‖) :=
  ((Λ D).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (Λ_norm D) (norm_nonneg _)).trans_eq
    (by rw [FaceTraces.insert_norm]))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M)

def torsion (x : Base) : X := WithLp.toLp 2 fun i => Commutator.Q H i x

theorem b_torsion (x : Base) (w : W) (i : Fin 2) :
    b D (torsion H x) w i = Commutator.twist H i x • D.S w := b_apply D _ _ _

end Curvature.Optical.Massive.Correction
