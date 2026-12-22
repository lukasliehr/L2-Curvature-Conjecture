import Curvature.Geometry.Optical
import Curvature.Geometry.NormalFoliation.Connection

/-!
# Derivatives of the future normal

Part (4) of `st:geometry:optical-basic`. The two right hand sides
are actual leaf vectors, included with vanishing time component.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

theorem pair_constant {Y Z : TangentField (ℝ × E) (I × M)}
    (hY : SmoothOn Y U) (hZ : SmoothOn Z U) {c : ℝ}
    (hc : ∀ q ∈ U, a.metric q (Y q) (Z q) = c) (ho : IsOpen U) (hp : p ∈ U)
    (x : TangentSpace A p) :
    a.metric p (a.smooth.vectorDerivative Y p x) (Z p) +
    a.metric p (Y p) (a.smooth.vectorDerivative Z p x) = 0 := by
  let X : TangentField (ℝ × E) (I × M) := fun _ => (x : ℝ × E)
  have he : (fun q => a.metric q (Y q) (Z q)) =ᶠ[𝓝 p] fun _ => c :=
    (ho.eventually_mem hp).mono hc
  have hh := a.smooth.cov_compatible X
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hZ.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  refine hh.symm.trans ?_
  change mfderiv A 𝓘(ℝ,ℝ) _ p (X p) = 0
  rw [he.mfderiv_eq,mfderiv_const]
  rfl

theorem derivative_T_perp (a : Data (E := E) I M) (p : I × M) (x : TangentSpace A p) :
    a.metric p (a.T p) (a.smooth.vectorDerivative a.T p x) = 0 := by
  have hh := pair_constant (a := a) a.T_smooth.contMDiffOn a.T_smooth.contMDiffOn
    (fun q _ => a.unit q) isOpen_univ (mem_univ p) x
  rw [a.metric_symm p _ (a.T p)] at hh
  linarith

theorem spatial_second_symm (a : Data (E := E) I M) (t : I) (y : M)
    (v w : TangentSpace S y) :
    a.second t y v w = a.second t y w v := by
  rw [Data.second,dif_pos t.property]
  exact (embedded a t).form_symm y v w

def kappaSharp (p : I × M) : TangentSpace S p.2 :=
  ((a.riemannian p.1 p.1.property).toSmoothMetric.flat p.2).symm (f.kappa p).toLinearMap

theorem kappaSharp_pair (p : I × M) (v : TangentSpace S p.2) :
    a.h p.1 p.2 (f.kappaSharp p) v = f.kappa p v :=
  (a.riemannian p.1 p.1.property).toSmoothMetric.sharp_apply (f.kappa p).toLinearMap v

theorem normal_T (p : I × M) :
    a.smooth.cov f.N a.T p = (0,-f.kappaSharp p) := by
  have ht := (horizontal_iff a p _).mp (derivative_T_perp a p (f.N p))
  refine Prod.ext ht ?_
  apply (a.riemannian p.1 p.1.property).toSmoothMetric.nondegenerate p.2
  ext v
  change a.h p.1 p.2 ((a.smooth.cov f.N a.T p : ℝ × E).2) v = a.h p.1 p.2 (-f.kappaSharp p) v
  have hh : a.h p.1 p.2 (-f.kappaSharp p) v = -a.h p.1 p.2 (f.kappaSharp p) v := by
    rw [map_neg (a.h p.1 p.2) (f.kappaSharp p)]
    rfl
  rw [hh,f.kappaSharp_pair,f.kappa_apply,neg_neg,a.metric_apply]
  simp only [mul_zero,zero_add]

def logGradient (a : Data (E := E) I M) (p : I × M) : TangentSpace S p.2 :=
  gradient S (a.h p.1) (fun x => Real.log (a.lapseValue (p.1,x))) p.2

theorem acceleration_T (a : Data (E := E) I M) (p : I × M) :
    a.smooth.cov a.T a.T p = (0,logGradient a p) := by
  let χ := chartAt E p.2
  have hx : p.2 ∈ χ.source := mem_chart_source _ _
  have hχ : χ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas (n := ∞) p.2
  have hp : p ∈ (box p.1 χ).source := mem_chart_source (ℝ × E) p
  have hz : box p.1 χ p ∈ ((I : Set ℝ) ×ˢ χ.target) := ⟨p.1.property,χ.map_source hx⟩
  have B := a.block p.1 hχ
  have hd := a.smooth.vectorDerivative_inChart (box_atlas p.1 hχ) hp
    (a.T_smooth.mdifferentiable (by simp) p) (a.T p)
  have hV := a.T_inChart p.1 hχ |>.eventuallyEq_of_mem
    ((box p.1 χ).open_target.mem_nhds ((box p.1 χ).map_source hp))
  rw [hV.fderiv_eq,a.T_coordinates p.1 hχ hp] at hd
  apply (differential (box_atlas p.1 hχ) hp).injective
  rw [SmoothMetric.cov,hd,B.acceleration_log hz,box_deriv p.1 hχ hp]
  refine Prod.ext rfl ?_
  let l := fun x => Real.log (a.lapseValue (p.1,x))
  have hl : ContMDiff S 𝓘(ℝ,ℝ) ∞ l :=
    (show ContMDiff A 𝓘(ℝ,ℝ) ∞ (Real.log ∘ a.lapseValue) from fun q =>
      (Real.contDiffAt_log.mpr (a.lapse_pos q).ne').comp_contMDiffAt
        (a.lapse_smooth q)).comp (leaf_smooth p.1)
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp_of_eq (hl.mdifferentiable (by simp) p.2) hi (χ.left_inv hx)
  rw [mfderiv_eq_fderiv,χ.left_inv hx] at he
  have hn : DifferentiableAt ℝ (Real.log ∘ a.lapseIn χ) (box p.1 χ p) :=
    ((B.lapse.log (fun z hz => (B.positive z hz).ne')).contDiffAt
    (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  change grad (a.spatialIn χ) (Real.log ∘ a.lapseIn χ) (box p.1 χ p) =
    differential hχ hx (gradient S (a.h p.1) l p.2)
  rw [grad,spatialD,← slice_derivative hn]
  change (coefficients χ (a.h p.1) (χ p.2)).inverse
    (fderiv ℝ (l ∘ χ.symm) (χ p.2)) = _
  have H := ((a.riemannian p.1 p.1.property).toSmoothMetric.chart_metric hχ).invertible _
    (χ.map_source hx)
  apply H.injective
  rw [H.self_apply_inverse]
  ext u
  rw [coefficients_apply hχ hx,ContinuousLinearEquiv.symm_apply_apply,
    (a.riemannian p.1 p.1.property).toSmoothMetric.gradient_pairing,he]
  rfl

theorem generator_D_T (p : I × M) :
    a.smooth.cov f.L a.T p = (0,logGradient a p - f.kappaSharp p) := by
  change a.smooth.vectorDerivative a.T p (a.T p + f.N p) = _
  rw [map_add]
  change a.smooth.cov a.T a.T p + a.smooth.cov f.N a.T p = _
  rw [acceleration_T,f.normal_T]
  exact Prod.ext (zero_add _) (sub_eq_add_neg _ _).symm

end Curvature.Optical.Phase
