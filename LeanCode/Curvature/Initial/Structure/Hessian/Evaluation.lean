import Curvature.Initial.LevelData
import Curvature.Initial.Structure.Normal.Gradient
import Curvature.Geometry.Optical.Forms

/-!
# Evaluation of the scalar Hessian

For Lemma 49.9(b) use the ordered covariant tensor with the
direction of differentiation first. Pairing its two arguments
agrees with pairing the derivative of the gradient.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {f : M → ℝ}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem evaluate_two {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (T : Tensor E 0 2) (v w : E) :
    Tensor.evaluate Fin.elim0 ![v,w] T =
      Tensor.scalarEquiv E (Tensor.insert 0 w (Tensor.insert 0 v T)) := by
  rw [← Optical.value_scalar _ Fin.elim0,Optical.value_insert,Optical.value_insert]
  have he : (Fin.cons v (Fin.cons w (Fin.elim0 : Fin 0 → E)) : Fin 2 → E) = ![v,w] := by
    funext j
    fin_cases j <;> rfl
  rw [he]

theorem hessian_value (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hp : p ∈ U) (v w : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![v,w] (D.hessian f p) =
      g p (D.metric.vectorDerivative (gradient I g f) p v) w := by
  letI := tangent_finite I p
  rw [evaluate_two]
  exact D.hessian_pair hf hp v w

theorem hessian_symmetric (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hp : p ∈ U) (v w : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![v,w] (D.hessian f p) =
      Tensor.evaluate Fin.elim0 ![w,v] (D.hessian f p) := by
  letI := tangent_finite I p
  obtain ⟨X,hX,rfl⟩ := prescribed p v
  obtain ⟨Y,hY,rfl⟩ := prescribed p w
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  rw [evaluate_two,evaluate_two,hessian,
    Tensor.hessian_symm _ _ ho hm (hf.mono inter_subset_left)
      (hX.mono inter_subset_right) (hY.mono inter_subset_right)]

theorem leaf_hessian_value (s : ℝ) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ v w : TangentSpace J x,
    Tensor.evaluate Fin.elim0 ![v,w] (D.leafHessian s f x) =
      D.gamma s x ((D.riemannian s).vectorDerivative (D.grad s (f ∘ Subtype.val)) x v) w := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite J x
  intro v w
  let F : level U u s → ℝ := f ∘ Subtype.val
  have hF : ContMDiffOn J 𝓘(ℝ,ℝ) ∞ F univ :=
    hf.comp (D.embedded s).inclusion_smooth.contMDiffOn (fun z _ => z.property.1)
  obtain ⟨X,_,rfl⟩ := prescribed x v
  obtain ⟨Y,hY,rfl⟩ := prescribed x w
  have ho := (chartAt Plane x).open_source
  have hm := mem_chart_source Plane x
  let R := D.riemannian s
  have hv := (Optical.smooth_gradient R.toSmoothMetric isOpen_univ hF).contMDiffAt univ_mem
    (x := x)
  have hw := hY.contMDiffAt (ho.mem_nhds hm)
  have H := R.toSmoothMetric.cov_compatible X (hv.mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp))
  have he : (fun q => D.gamma s q (gradient J (D.gamma s) F q) (Y q)) = act Y F :=
    funext fun _ => R.gradient_pairing F _ _
  rw [he,R.gradient_pairing] at H
  rw [evaluate_two,leafHessian,Tensor.hessian_apply _ _ ho hm
    (hF.mono (subset_univ _)) X hY,H]
  exact add_sub_cancel_right _ _

end Curvature.Initial.LocalLevels.Data
