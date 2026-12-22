import Curvature.Geometry.OpticalBasic

/-!
# The lapse derivative and the generator acceleration

Lemma `st:fd010-2:normalization`. The unscaled null gradient is geodesic.
The time component fixes the coefficient after rescaling, with the
sign determined by the convention for the spatial second form.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

theorem gradient_null_derivative (hp : p ∈ U) (x : TangentSpace A p) :
    a.metric p (a.smooth.vectorDerivative (gradient A a.metric f.u) p x)
      (gradient A a.metric f.u p) = 0 := by
  have hk := smooth_gradient a.smooth f.isOpen f.smooth
  have he := pair_constant (a := a) hk hk f.null f.isOpen hp x
  rw [a.metric_symm p (gradient A a.metric f.u p)] at he
  linarith

theorem gradient_geodesic (hp : p ∈ U) :
    a.smooth.cov (gradient A a.metric f.u) (gradient A a.metric f.u) p = 0 := by
  let K := gradient A a.metric f.u
  let b := finBasis ℝ (ℝ × E)
  have hc := chart_mem_maximalAtlas (I := A) (n := ∞) p
  let W := (chartAt (ℝ × E) p).source
  have hw : p ∈ W := mem_chart_source _ _
  have hx : p ∈ U ∩ W := ⟨hp,hw⟩
  have ho := f.isOpen.inter (chartAt (ℝ × E) p).open_source
  have hk := smooth_gradient a.smooth f.isOpen f.smooth
  apply a.smooth.nondegenerate p
  ext x
  let D := Atlas.differential hc hw
  let X := Atlas.constantField (chartAt (ℝ × E) p) (D x)
  have he : X p = x :=
    (show (mfderiv A A (chartAt (ℝ × E) p) p).IsInvertible from ⟨D,rfl⟩).inverse_apply_self x
  have hX : SmoothOn X W := Atlas.constantField_smooth hc _
  rw [map_zero,zero_apply, SmoothMetric.cov,← he,← f.hessian_pair hp,
    Tensor.hessian_symm b a.smooth ho hx (f.smooth.mono inter_subset_left)
      (hk.mono inter_subset_left) (hX.mono inter_subset_right),
    f.hessian_pair hp,f.gradient_null_derivative hp]

theorem generator_gradient (hp : p ∈ U) :
    a.smooth.cov f.L (gradient A a.metric f.u) p = 0 := by
  have he := f.gradient_geodesic hp
  rw [SmoothMetric.cov] at he
  rw [SmoothMetric.cov,f.generator hp,map_smul,he,smul_zero]

theorem generator_acceleration (hp : p ∈ U) :
    a.smooth.cov f.L f.L p = ((f.b p)⁻¹ * act f.L f.b p) • f.L p := by
  have hs := smooth_gradient a.smooth f.isOpen f.smooth
  have he : ∀ᶠ q in 𝓝 p, f.L q = ((-f.b) • gradient A a.metric f.u) q :=
    (f.isOpen.eventually_mem hp).mono fun _ hq => f.generator hq
  rw [a.smooth.cov_congr (X := f.L) rfl he,a.smooth.cov_leibniz (f := -f.b) f.L
      ((hs.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
      ((f.smooth_b.neg.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)),
    f.generator_gradient hp,smul_zero,add_zero,act,mvfderiv_neg,neg_apply,
    f.grad_generator hp,smul_smul,neg_mul_neg,mul_comm]
  rfl

theorem log_lapse_N (hp : p ∈ U) :
    a.metric p (f.N p) (a.smooth.cov a.T a.T p) =
      act f.N (Real.log ∘ a.lapseValue) p := by
  have hl : ContMDiff A 𝓘(ℝ,ℝ) ∞ (Real.log ∘ a.lapseValue) := fun q =>
    (Real.contDiffAt_log.mpr (a.lapse_pos q).ne').comp_contMDiffAt (a.lapse_smooth q)
  have hd := mfderiv_comp p.2 (hl.mdifferentiable (by simp) p)
    ((leaf_smooth p.1).mdifferentiable (by simp) p.2)
  rw [a.metric_symm,acceleration_T,act,f.leafN_eq hp,a.metric_apply]
  simp only [mul_zero,zero_add]
  rw [logGradient,(a.riemannian p.1 p.1.property).toSmoothMetric.gradient_pairing]
  have h := DFunLike.congr_fun hd (f.leafN p.1 p.2)
  exact h.trans (congrArg (mvfderiv A (Real.log ∘ a.lapseValue) p)
    (leaf_deriv p.1 p.2 (f.leafN p.1 p.2)))

theorem generator_T_pair (hp : p ∈ U) :
    a.metric p (f.L p) (a.smooth.cov f.L a.T p) = -f.d p := by
  have hN : a.metric p (f.N p) (a.smooth.cov f.N a.T p) =
      -f.kappa p (f.N p : ℝ × E).2 := by
    have he : ((0:ℝ),(f.N p : ℝ × E).2) = f.N p := Prod.ext (f.horizontal_N p).symm rfl
    rw [f.kappa_apply,he,neg_neg,a.metric_symm]
  rw [show f.L p = a.T p + f.N p from rfl,map_add,add_apply,
    SmoothMetric.cov,derivative_T_perp,zero_add,show f.L p = a.T p + f.N p from rfl,
    map_add,map_add]
  change a.metric p (f.N p) (a.smooth.cov a.T a.T p) +
    a.metric p (f.N p) (a.smooth.cov f.N a.T p) = _
  rw [f.log_lapse_N hp,hN,d]
  ring

theorem normalized (hp : p ∈ U) : (f.b p)⁻¹ * act f.L f.b p = -f.d p := by
  have he := pair_constant (a := a) f.smooth_L a.T_smooth.contMDiffOn
    (fun q _ => f.generator_T q) f.isOpen hp (f.L p)
  change a.metric p (a.smooth.cov f.L f.L p) (a.T p) +
    a.metric p (f.L p) (a.smooth.cov f.L a.T p) = 0 at he
  rw [f.generator_acceleration hp,map_smul,smul_apply,smul_eq_mul,f.generator_T,
    f.generator_T_pair hp] at he
  linarith

theorem generator_b (hp : p ∈ U) : act f.L f.b p = -f.b p * f.d p := by
  have h := congrArg (fun r => f.b p * r) (f.normalized hp)
  rw [← mul_assoc,mul_inv_cancel₀ (f.positive_b hp).ne',one_mul,mul_neg,← neg_mul] at h
  exact h

theorem generator_self (hp : p ∈ U) : a.smooth.cov f.L f.L p = -f.d p • f.L p := by
  rw [f.generator_acceleration hp,f.normalized hp]

end Curvature.Optical.Phase
