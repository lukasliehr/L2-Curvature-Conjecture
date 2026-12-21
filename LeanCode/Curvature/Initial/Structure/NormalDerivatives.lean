import Curvature.DivCurl.Notation.Components
import Curvature.Initial.Structure.NormalDerivatives.First

/-!
# Tangential bound for the projected lapse gradient

The tangential derivative of the projected gradient is measured in
all output slots, including the normal slot. This yields the first
length estimate of `st:x3-067:normal-derivatives`.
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


theorem tangentV_le (hp : p ∈ U) :
    tangentV D p fr ≤ hess D p fr + 36 * second D p fr * da g u p := by
  let B := fun z : R2 => D.lapseHessian p (proj g u p (fr z.1)) (proj g u p (fr z.2))
  unfold tangentV
  refine (compare _ B (c := 4 * second D p fr * da g u p) ?_).trans ?_
  · intro z
    dsimp only [B]
    rw [D.covV_projected hp]
    have ht : |D.theta p (fr z.1) (fr z.2)| ≤ second D p fr :=
      entry (fun w : R2 => D.theta p (fr w.1) (fr w.2)) z
    rw [show ∀ x y z : ℝ, x - y - z - x = -(y + z) by intros; ring,abs_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul (q_le D he hp) ht (abs_nonneg _) (Real.sqrt_nonneg _)
    have h₂ := mul_le_mul (theta_v D he hp z.1) (n_le D he hp z.2) (abs_nonneg _)
      ((abs_nonneg _).trans (theta_v D he hp z.1))
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  · refine add_le_add (double_projection D he hp) (le_of_eq ?_)
    norm_num [R2]; ring


/-- The two-index square sums are the ambient tensor lengths. -/
theorem tensor_length (B : BilinearField I M) :
    D.metric.tensorNorm (Tensor.ofFormField B p) =
      length (fun z : R2 => B p (fr z.1) (fr z.2)) := by
  letI := tangent_finite I p
  have hh : ∀ i j, D.metric.flat p (fr i) (fr j) = if i = j then 1 else 0 := he
  rw [IsRiemannian.tensorNorm,DivCurl.tensorNorm_block hh,DivCurl.blockNorm]
  symm
  rw [← Real.sqrt_sq (nonneg (fun z : R2 => B p (fr z.1) (fr z.2))),square,
    Fintype.sum_prod_type]
  simp only [Tensor.ofFormField,DivCurl.tensorBlock_ofBilinear]
  rfl

theorem lengths (hp : p ∈ U) :
    D.metric.tensorNorm (Tensor.ofFormField D.theta p) = second D p fr ∧
    D.metric.tensorNorm (Tensor.ofFormField
      (fun x => (g x).comp (D.metric.vectorDerivative N x)) p) = firstN D p fr ∧
    D.metric.tensorNorm (Tensor.ofFormField
      (fun x => (g x).comp ((D.metric.vectorDerivative Vₐ x).comp (proj g u x))) p) =
        tangentV D p fr ∧
    D.metric.tensorNorm (Tensor.ofFormField (fun x => (g x).comp
      ((D.metric.vectorDerivative (gradient I g a) x).comp (proj g u x))) p) =
        hess D p fr := by
  refine ⟨tensor_length D he _,tensor_length D he _,tensor_length D he _,?_⟩
  rw [tensor_length D he,hess]
  simp only [lapseHessian,D.hessian_value D.smooth_lapse hp]
  rfl

omit he

/-- The tangential derivative bound, without a choice of frame. -/
theorem tangent_bound (hp : p ∈ U) :
    D.metric.tensorNorm (Tensor.ofFormField
      (fun x => (g x).comp ((D.metric.vectorDerivative Vₐ x).comp (proj g u x))) p) ≤
    D.metric.tensorNorm (Tensor.ofFormField (fun x => (g x).comp
      ((D.metric.vectorDerivative (gradient I g a) x).comp (proj g u x))) p) +
    36 * D.metric.tensorNorm (Tensor.ofFormField D.theta p) * da g u p := by
  have H := D.metric.exists_ortho p
  rw [D.dim] at H
  obtain ⟨b,hb⟩ := H
  obtain ⟨h₁,_,h₃,h₄⟩ := lengths D hb hp
  rw [h₁,h₃,h₄]
  exact tangentV_le D hb hp

/-- The normal derivative bound, with dependence on the lapse lower bound. -/
theorem normal_bound (hp : p ∈ U) {c : ℝ} (hc : 0 < c) (ha : c ≤ a p) :
    D.metric.tensorNorm (Tensor.ofFormField
      (fun x => (g x).comp (D.metric.vectorDerivative N x)) p) ≤
    D.metric.tensorNorm (Tensor.ofFormField D.theta p) + 9 * c⁻¹ * da g u p := by
  have H := D.metric.exists_ortho p
  rw [D.dim] at H
  obtain ⟨b,hb⟩ := H
  obtain ⟨h₁,h₂,_⟩ := lengths D hb hp
  rw [h₁,h₂]
  exact firstN_le D hb hp hc ha

end NormalDerivatives
end Curvature.Initial.LocalLevels.Data
