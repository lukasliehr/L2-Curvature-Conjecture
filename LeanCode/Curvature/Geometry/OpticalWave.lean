import Curvature.Geometry.OpticalNormalization
import Curvature.Geometry.OpticalCurvature.Trace
import Curvature.Geometry.NormalWave

/-!
# Divergence of the generator and wave of the phase

Lemma `st:fd010-2:wave`. Use the signed trace of the actual
covariant derivative on the manifold. The product rule contributes
a rank-one endomorphism whose trace is the generator derivative.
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
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable {W : Set (I × M)} {X Y : TangentField (ℝ × E) (I × M)}

theorem divergence_L (hp : p ∈ U) :
    Current.divergence a.smooth f.L p = f.tau p - f.d p := by
  letI := tangent_finite A p
  obtain ⟨e,he⟩ := (f.screen.validAt hp).ortho
  have hn := f.generator_D_null hp (f.N p)
  rw [show f.L p = a.T p + f.N p from rfl,map_add] at hn
  have ht := f.generator_self hp
  change a.smooth.vectorDerivative f.L p (a.T p + f.N p) = -f.d p • f.L p at ht
  rw [map_add] at ht
  have hx := congrArg (fun v => a.metric p v (a.T p)) ht
  rw [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,f.generator_T] at hx
  rw [Current.divergence,f.signed_trace hp he,(f.screen_sums hp he).1]
  have h (i) : bilinear (f.chi p) (e i) (e i) =
      a.metric p (a.smooth.vectorDerivative f.L p (e i).val) (e i).val := by
    rw [f.chi_apply,Screen.proj_eq _ (e i).property]
  simp only [ContinuousLinearMap.coe_coe,h]
  linarith only [hn,hx]

theorem divergence_product (hp : p ∈ U) {c : I × M → ℝ}
    (hc : MDifferentiableAt A 𝓘(ℝ,ℝ) c p) :
    Current.divergence a.smooth (c • f.L) p =
      c p * Current.divergence a.smooth f.L p + act f.L c p := by
  letI := tangent_finite A p
  have h : (a.smooth.vectorDerivative (c • f.L) p).toLinearMap =
      (mvfderiv A c p).toLinearMap.smulRight (f.L p) +
      c p • (a.smooth.vectorDerivative f.L p).toLinearMap := by
    apply LinearMap.ext
    intro v
    let V : TangentField (ℝ × E) (I × M) := fun _ => (v : ℝ × E)
    exact a.smooth.cov_leibniz V
      ((f.smooth_L.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)) hc
  rw [Current.divergence,h,map_add,map_smul,LinearMap.trace_smulRight,smul_eq_mul,add_comm]
  rfl

theorem generator_reciprocal (hp : p ∈ U) :
    act f.L (act a.T f.u) p = (f.b p)⁻¹ * f.d p := by
  have hm := f.isOpen.mem_nhds hp
  have hd := (f.smooth_b.contMDiffAt hm).mdifferentiableAt (by simp)
  have he := (f.smooth_timeDerivative.contMDiffAt hm).mdifferentiableAt (by simp)
  have h : f.b * act a.T f.u =ᶠ[𝓝 p] fun _ => 1 := by
    filter_upwards [hm] with q hq
    exact inv_mul_cancel₀ (f.positive q hq).ne'
  have ht : mvfderiv A (f.b * act a.T f.u) p = 0 :=
    (h.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))).trans mfderiv_const
  rw [mvfderiv_mul hd he] at ht
  have hh := DFunLike.congr_fun ht (f.L p)
  rw [add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,zero_apply] at hh
  have hb := f.generator_b hp
  rw [act] at hb
  rw [hb] at hh
  rw [← (f.length hp).2,act]
  apply mul_left_cancel₀ (f.positive_b hp).ne'
  linarith only [hh]

theorem wave (hp : p ∈ U) : a.smooth.wave f.u p = -(f.b p)⁻¹ * f.tau p := by
  let c := -(act a.T f.u)
  have he : ∀ᶠ q in 𝓝 p, gradient A a.metric f.u q = (c • f.L) q := by
    filter_upwards [f.isOpen.eventually_mem hp] with q hq
    rw [f.grad_generator hq,← (f.length hq).2]
    rfl
  have hv : a.smooth.vectorDerivative (gradient A a.metric f.u) p =
      a.smooth.vectorDerivative (c • f.L) p := by
    apply ContinuousLinearMap.ext
    intro v
    let V : TangentField (ℝ × E) (I × M) := fun _ => (v : ℝ × E)
    exact a.smooth.cov_congr (X := V) rfl he
  have hd : MDifferentiableAt A 𝓘(ℝ,ℝ) c p :=
    ((f.smooth_timeDerivative.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)).neg
  have ht : act f.L c p = -((f.b p)⁻¹ * f.d p) := by
    rw [← f.generator_reciprocal hp,act,act]
    simp only [c,mvfderiv_neg,neg_apply]
  have hh : a.smooth.wave f.u p = Current.divergence a.smooth (c • f.L) p := by
    rw [SmoothMetric.wave,Current.divergence,hv]
    rfl
  rw [hh,f.divergence_product hp hd,ht,f.divergence_L hp,
    show c p = -(f.b p)⁻¹ from congrArg Neg.neg (f.length hp).2]
  ring

end Curvature.Optical.Phase
