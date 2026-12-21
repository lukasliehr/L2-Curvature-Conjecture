import Curvature.Initial.Structure.NormalDerivatives.Frame

/-!
# Tangential differential of the projected gradient, and differential of the normal

Pointwise tensor estimates for `st:x3-067:normal-derivatives`.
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
include D he


theorem theta_v (hp : p ∈ U) (j : Fin 3) :
    |D.theta p (Vₐ p) (fr j)| ≤ 3 * second D p fr * da g u p := by
  have hv (i : Fin 3) : |fr.repr (Vₐ p) i| ≤ da g u p := by
    have hh : g p (Vₐ p) (fr i) = fr.repr (Vₐ p) i := he.coord _ _
    rw [← hh]
    exact v_le D he hp i
  have ht (i : Fin 3) : |D.theta p (fr i) (fr j)| ≤ second D p fr :=
    entry (fun z : R2 => D.theta p (fr z.1) (fr z.2)) (i,j)
  rw [D.theta_symm hp]
  conv_lhs => rw [← fr.sum_repr (Vₐ p)]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, da g u p * second D p fr := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,D.theta_symm hp]
      exact mul_le_mul (hv i) (ht i) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp; ring

theorem alpha_le (hp : p ∈ U) {c : ℝ} (hc : 0 < c) (ha : c ≤ a p) (j : Fin 3) :
    |g p (D.alpha p) (fr j)| ≤ c⁻¹ * da g u p := by
  rw [D.alpha_eq hp,map_smul,smul_apply,smul_eq_mul,abs_mul,abs_neg,
    abs_of_pos (inv_pos.mpr (hc.trans_le ha))]
  exact mul_le_mul (inv_anti₀ hc ha)
    (v_le D he hp j) (abs_nonneg _) (inv_nonneg.mpr hc.le)

theorem firstN_le (hp : p ∈ U) {c : ℝ} (hc : 0 < c) (ha : c ≤ a p) :
    firstN D p fr ≤ second D p fr + 9 * c⁻¹ * da g u p := by
  unfold firstN second
  refine (compare _ (fun z : R2 => D.theta p (fr z.1) (fr z.2))
    (c := c⁻¹ * da g u p) ?_).trans_eq ?_
  · intro z
    rw [D.derivative_pair hp,add_sub_cancel_left,abs_mul,D.metric.symm p (fr z.1)]
    exact (mul_le_mul (n_le D he hp _) (alpha_le D he hp hc ha _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  · norm_num [R2]; ring

end NormalDerivatives
end Curvature.Initial.LocalLevels.Data
