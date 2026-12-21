import Curvature.Initial.Structure.NormalDerivatives

/-!
# Ambient derivative of the normal acceleration

For `st:x3-067:normal-derivatives`, the Hessian is needed only with its
first argument projected. The normal derivative of the projected lapse
gradient and its tangential derivative together control every component
of the derivative of the acceleration.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

local notation "N" => normal g u
local notation "a" => lapse g u
local notation "Vₐ" => dP g u (lapse g u)

namespace NormalDerivatives

local notation "T" => TangentSpace I p
variable {fr : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,V) p)}
  (he : Observer.OrthoFrame (ι := Fin 3) (g p).toBilinForm fr)



def A (c : ℝ) : ℝ := c⁻¹ * (18 + 3 * c⁻¹)

theorem A_pos {c : ℝ} (hc : 0 < c) : 0 < A c := by
  unfold A
  positivity

private theorem combine {d b H k : ℝ} (hh : 0 ≤ H) (hk : 0 ≤ k) :
    d * (k * d) + (4 * H + 36 * b * d + 2 * k * d ^ 2) ≤
      (18 + 3 * k) * (H + b ^ 2 + d ^ 2) := by
  nlinarith only [hh,sq_nonneg (b - d),mul_nonneg hk (add_nonneg hh (sq_nonneg b))]

include D he

theorem hess_normal_entry (hp : p ∈ U) (j : Fin 3) :
    |D.lapseHessian p (proj g u p (fr j)) (N p)| ≤ 3 * hess D p fr := by
  have hn (i : Fin 3) : |fr.repr (N p) i| ≤ 1 := by
    have hh : g p (N p) (fr i) = fr.repr (N p) i := he.coord _ _
    rw [← hh]
    exact n_le D he hp i
  have ht (i : Fin 3) :
      |D.lapseHessian p (proj g u p (fr j)) (fr i)| ≤ hess D p fr :=
    entry (fun z : R2 => D.lapseHessian p (proj g u p (fr z.1)) (fr z.2)) (j,i)
  simp only [lapseHessian,D.hessian_value D.smooth_lapse hp] at ht ⊢
  conv_lhs => rw [← fr.sum_repr (N p)]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, hess D p fr := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact (mul_le_mul (hn i) (ht i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

theorem covV_normal_entry (hp : p ∈ U) {c : ℝ} (hc : 0 < c) (ha : c ≤ a p)
    (j : Fin 3) :
    |D.covV p (N p) (fr j)| ≤ 3 * hess D p fr + 2 * c⁻¹ * da g u p ^ 2 := by
  have hi : |(a p)⁻¹| ≤ c⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hc.trans_le ha))]
    exact inv_anti₀ hc ha
  have hv : |g p (Vₐ p) (Vₐ p)| ≤ da g u p ^ 2 := by
    rw [abs_of_nonneg (g_nonneg he _)]
    exact v_sq D he hp
  have h₁ := mul_le_mul
    (mul_le_mul hi (q_le D he hp) (abs_nonneg _) (inv_nonneg.mpr hc.le))
    (v_le D he hp j) (abs_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hc.le) (Real.sqrt_nonneg _))
  have h₂ := mul_le_mul
    (mul_le_mul hi hv (abs_nonneg _) (inv_nonneg.mpr hc.le))
    (n_le D he hp j) (abs_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hc.le) (sq_nonneg _))
  rw [D.covV_normal hp]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  simp only [abs_mul]
  exact (add_le_add (add_le_add (hess_normal_entry D he hp j) h₁) h₂).trans_eq (by ring)

theorem covV_entry (hp : p ∈ U) {c : ℝ} (hc : 0 < c) (ha : c ≤ a p)
    (i j : Fin 3) :
    |D.covV p (fr i) (fr j)| ≤
      4 * hess D p fr + 36 * second D p fr * da g u p + 2 * c⁻¹ * da g u p ^ 2 := by
  have ht : |D.covV p (proj g u p (fr i)) (fr j)| ≤ tangentV D p fr :=
    entry (fun z : R2 => D.covV p (proj g u p (fr z.1)) (fr z.2)) (i,j)
  have heq : D.covV p (fr i) (fr j) = D.covV p (proj g u p (fr i)) (fr j) +
      g p (N p) (fr i) * D.covV p (N p) (fr j) := by
    simp only [covV,proj_apply,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    ring
  rw [heq]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (ht.trans (tangentV_le D he hp))
    (mul_le_mul (n_le D he hp i) (covV_normal_entry D he hp hc ha j)
      (abs_nonneg _) zero_le_one)).trans_eq (by ring)

theorem alpha_bound (hp : p ∈ U) {c : ℝ} (hc : 0 < c) (ha : c ≤ a p) (i j : Fin 3) :
    |g p (D.metric.vectorDerivative D.alpha p (fr i)) (fr j)| ≤
      A c * (hess D p fr + second D p fr ^ 2 + da g u p ^ 2) := by
  have hd : |mvfderiv I a p (fr i)| ≤ da g u p := by
    rw [← D.metric.gradient_pairing]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt (g_nonneg he _)]
    exact coord_sq he _ _
  have heq : a p * g p (D.metric.vectorDerivative D.alpha p (fr i)) (fr j) =
      -(mvfderiv I a p (fr i)) * g p (D.alpha p) (fr j) - D.covV p (fr i) (fr j) := by
    rw [covV,D.lapse_gradient_derivative hp,map_add,map_smul,map_smul,add_apply,
      smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have hα := mul_le_mul hd (alpha_le D he hp hc ha j) (abs_nonneg _)
    (Real.sqrt_nonneg _)
  rw [A,mul_assoc,le_inv_mul_iff₀ hc]
  refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (hc.trans_le ha),← abs_mul,heq]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_neg]
  exact (add_le_add hα (covV_entry D he hp hc ha i j)).trans
    (combine (nonneg _) (inv_nonneg.mpr hc.le))

end NormalDerivatives
end Curvature.Initial.LocalLevels.Data
