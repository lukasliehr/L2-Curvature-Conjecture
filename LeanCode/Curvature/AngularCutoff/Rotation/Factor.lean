import Curvature.Angular.Sphere
import Curvature.AngularCutoff.Positive.Polar
import Curvature.Geometry.Christoffel
import Curvature.Restart.Completed.Covectors

/-!
# The rotation at one point

For Lemma `st:a16-alignment:rotation`. The matrix of a frame which is
orthonormal for a form close to the Euclidean product is close to its polar
factor. On the eigenvectors of the positive factor `S` one has
`|s-1| ≤ |s²-1|`, and `s²` is the squared length of the image of a unit
vector. The distance to the polar factor is the norm of `S-1`.
-/

open Module Set
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section

namespace Curvature.AngularCutoff.Rotation

open Angular (Space)
open Chart (Form)
open Restart.Completed (sum_axis)
open Sobolev (axis norm_axis)

/-- A form whose Cartesian components are close to the identity in square sum length. -/
theorem near_identity {B : Form Space} {c : ℝ}
    (hc : √(∑ I : Fin 3 × Fin 3, (B (axis I.1) (axis I.2) - if I.1 = I.2 then 1 else 0) ^ 2) ≤ c)
    (u v : Space) : |B u v - ⟪u,v⟫| ≤ c * ‖u‖ * ‖v‖ := by
  let D (I : Fin 3 × Fin 3) : ℝ := B (axis I.1) (axis I.2) - if I.1 = I.2 then 1 else 0
  have h₁ : B u v = ∑ i, ∑ j, u i * v j * B (axis i) (axis j) := by
    conv_lhs => rw [← sum_axis u,← sum_axis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _) ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₂ : ⟪u,v⟫ = ∑ i, ∑ j, u i * v j * if i = j then 1 else 0 := by
    simp [PiLp.inner_apply,mul_comm]
  have he : B u v - ⟪u,v⟫ = ∑ I : Fin 3 × Fin 3, u I.1 * v I.2 * D I := by
    rw [h₁,h₂,Fintype.sum_prod_type,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
  have hs : ∑ I : Fin 3 × Fin 3, (u I.1 * v I.2) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,
      Finset.sum_mul_sum]
    simp only [mul_pow]
  have h := Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun I : Fin 3 × Fin 3 => u I.1 * v I.2) D)
  rw [he]
  refine h.trans ?_
  rw [hs,Real.sqrt_mul (by positivity),← mul_pow,Real.sqrt_sq (by positivity),mul_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- The polar factor of a frame which is orthonormal for a form close to the identity. -/
theorem polar_frame {K η : ℝ} (hK : 1 ≤ K) (hη : 0 ≤ η) {B : Form Space} {e : Fin 3 → Space}
    (ho : ∀ i l, B (e i) (e l) = if i = l then 1 else 0) (hl : ∀ v, ‖v‖ ^ 2 ≤ K * B v v)
    (hc : ∀ v, |B v v - ‖v‖ ^ 2| ≤ K * η * ‖v‖ ^ 2) :
    ∃ Q : Space ≃ₗᵢ[ℝ] Space, ∀ i, ‖e i - Q (axis i)‖ ≤ K ^ 2 * η := by
  have hK₀ : 0 < K := one_pos.trans_le hK
  let J : Space →L[ℝ] Space := ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (e i)
  have hJ (v : Space) : J v = ∑ i, v i • e i := by simp [J]
  have hB (v : Space) : B (J v) (J v) = ‖v‖ ^ 2 := by
    rw [hJ,EuclideanSpace.real_norm_sq_eq]
    simp [map_sum,ho,sq]
  have hu (v : Space) : ‖J v‖ ^ 2 ≤ K * ‖v‖ ^ 2 := (hl (J v)).trans_eq (by rw [hB])
  have hd (v : Space) : |‖J v‖ ^ 2 - ‖v‖ ^ 2| ≤ K ^ 2 * η * ‖v‖ ^ 2 := by
    have h := hc (J v)
    rw [hB,abs_sub_comm] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hu v) (by positivity)).trans_eq ?_)
    ring
  have hr : 0 < √(1 + K * η) := Real.sqrt_pos.mpr (by positivity)
  have hb (v : Space) : (√(1 + K * η))⁻¹ * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ √K * ‖v‖ := by
    constructor
    · rw [inv_mul_le_iff₀ hr]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      have h := (abs_le.mp (hc (J v))).2
      rw [hB] at h
      linarith
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow,Real.sq_sqrt hK₀.le]
      exact hu v
  obtain ⟨S,Q,hS,hq,-,⟨b,s,hs⟩,-,-,hn⟩ := Positive.polar rfl J (inv_pos.mpr hr) hb
  have hs₁ (i) : |s i - 1| ≤ K ^ 2 * η := by
    have h₀ : 0 < s i := (inv_pos.mpr hr).trans_le (hs i).1.1
    have h₁ : s i ^ 2 = ‖J (b i)‖ ^ 2 := by
      have h := hq (b i)
      rw [(hs i).2,map_smul,(hs i).2,smul_smul] at h
      have h' := congrArg (fun v => ⟪v,b i⟫) h
      simp only [real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
        real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one] at h'
      rw [sq]
      exact h'
    have h₂ := hd (b i)
    rw [← h₁,b.norm_eq_one,one_pow,mul_one,show s i ^ 2 - 1 = (s i - 1) * (s i + 1) by ring,
      abs_mul,abs_of_pos (by linarith : 0 < s i + 1)] at h₂
    exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith)).trans h₂
  have hS₁ : ‖(S : Space →L[ℝ] Space) - 1‖ ≤ K ^ 2 * η := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← b.sum_sq_norm_inner_right,mul_pow,← b.sum_sq_norm_inner_right v,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : ⟪b i,((S : Space →L[ℝ] Space) - 1) v⟫ = (s i - 1) * ⟪b i,v⟫ := by
      have h := hS.isSymmetric (b i) v
      change ⟪S (b i),v⟫ = ⟪b i,S v⟫ at h
      change ⟪b i,S v - v⟫ = _
      rw [inner_sub_right,← h,(hs i).2,real_inner_smul_left]
      ring
    rw [hi,norm_mul,mul_pow,Real.norm_eq_abs (s i - 1)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hs₁ i) 2) (sq_nonneg _)
  refine ⟨Q,fun i => ?_⟩
  have he : J (axis i) = e i := by
    rw [hJ]
    simp [axis]
  have h := (J - (Q.toContinuousLinearEquiv : Space →L[ℝ] Space)).le_opNorm (axis i)
  rw [norm_axis,mul_one,hn] at h
  change ‖J (axis i) - Q (axis i)‖ ≤ _ at h
  rw [he] at h
  exact h.trans hS₁

end Curvature.AngularCutoff.Rotation
