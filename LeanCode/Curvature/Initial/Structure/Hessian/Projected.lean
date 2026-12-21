import Curvature.Initial.Structure.Hessian.Evaluation
import Curvature.Initial.Structure.Hessian.Connection
import Curvature.Initial.Structure.Normal

/-!
# Differentiating the projected gradient

Lemma 49.9(b) (`st:initial-angular:structure`). Differentiation
of the normal component has a term along N, which disappears
only after pairing with a tangential vector. The remaining term
has the sign of the positive-normal second form.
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

include D in
theorem dP_decomposition (f : M → ℝ) :
    dP g u f = gradient I g f + (-1:ℝ) • (normalAction g u f • normal g u) := by
  funext x
  rw [dP,proj_apply,D.metric.symm x (normal g u x) (gradient I g f x),
    D.metric.gradient_pairing]
  change gradient I g f x - normalAction g u f x • normal g u x =
    gradient I g f x + (-1:ℝ) • (normalAction g u f x • normal g u x)
  rw [neg_one_smul,sub_eq_add_neg]

theorem dP_derivative (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hp : p ∈ U) (v : TangentSpace I p) :
    D.metric.vectorDerivative (dP g u f) p v =
      D.metric.vectorDerivative (gradient I g f) p v -
        (mvfderiv I (normalAction g u f) p v • normal g u p +
         normalAction g u f p • D.metric.vectorDerivative (normal g u) p v) := by
  obtain ⟨X,_,rfl⟩ := prescribed p v
  have hn := (D.smooth_normal.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have hg := ((Optical.smooth_gradient D.metric.toSmoothMetric D.open_set hf).contMDiffAt
    (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt I 𝓘(ℝ,ℝ) (normalAction g u f) p :=
    ((Optical.smooth_action D.metric.toSmoothMetric D.open_set D.smooth_normal hf).contMDiffAt
      (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have he := D.metric.toSmoothMetric.cov_linear_field X hg (hl.smul_section hn) (-1)
  rw [D.metric.toSmoothMetric.cov_leibniz X hn hl] at he
  rw [D.dP_decomposition f]
  simp only [neg_one_smul,sub_eq_add_neg] at he ⊢
  exact he

theorem dP_derivative_pair (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hp : p ∈ U) {v w : TangentSpace I p}
    (hv : mvfderiv I u p v = 0) (hw : mvfderiv I u p w = 0) :
    g p (D.metric.vectorDerivative (dP g u f) p v) w =
      Tensor.evaluate Fin.elim0 ![v,w] (D.hessian f p) -
        D.theta p v w * normalAction g u f p := by
  rw [D.dP_derivative hf hp,D.derivative_normal_tangent hp hv,
    map_sub,map_add,map_smul,map_smul,sub_apply,add_apply,smul_apply,smul_apply,
    (D.normal_iff hp w).mpr hw,smul_zero,zero_add,smul_eq_mul,D.shape_lower,
    D.hessian_value hf hp,mul_comm (normalAction g u f p)]

theorem leaf_hessian_projected (s : ℝ) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (x : level U u s) :
    letI := (D.embedded s).charted
    ∀ v w : TangentSpace J x,
      g x.val (D.metric.vectorDerivative (dP g u f) x.val (D.incl s x v)) (D.incl s x w) =
        Tensor.evaluate Fin.elim0 ![v,w] (D.leafHessian s f x) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro v w
  let Y := D.grad s (f ∘ Subtype.val)
  have hF : ContMDiffOn J 𝓘(ℝ,ℝ) ∞ (f ∘ (Subtype.val : level U u s → M)) univ :=
    hf.comp (D.embedded s).inclusion_smooth.contMDiffOn (fun z _ => z.property.1)
  have hY : SmoothOn Y univ := Optical.smooth_gradient (D.riemannian s).toSmoothMetric
    isOpen_univ hF
  have hZ := ((D.smooth_dP hf).contMDiffAt
    (D.open_set.mem_nhds x.property.1)).mdifferentiableAt (by simp)
  have hh := D.tangent_extension s x Y (hY.contMDiffAt univ_mem) (dP g u f) hZ
    (.of_forall fun z => D.grad_eq_proj s hf z) v
  rw [hh,map_sub,map_smul,sub_apply,smul_apply,
    (D.tangent_normal s x _).mp ⟨w,rfl⟩,smul_zero,sub_zero,
    D.leaf_hessian_value s hf x]
  rfl

theorem hessian_tangent (s : ℝ) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (x : level U u s) :
    letI := (D.embedded s).charted
    ∀ v w : TangentSpace J x,
      Tensor.evaluate Fin.elim0 ![D.incl s x v,D.incl s x w] (D.hessian f x.val) =
        Tensor.evaluate Fin.elim0 ![v,w] (D.leafHessian s f x) +
          D.theta x.val (D.incl s x v) (D.incl s x w) * normalAction g u f x.val := by
  letI := (D.embedded s).charted
  intro v w
  have hv := (D.tangent_iff s x _).mp ⟨v,rfl⟩
  have hw := (D.tangent_iff s x _).mp ⟨w,rfl⟩
  exact sub_eq_iff_eq_add.mp ((D.dP_derivative_pair hf x.property.1 hv hw).symm.trans
    (D.leaf_hessian_projected s hf x v w))

end Curvature.Initial.LocalLevels.Data
