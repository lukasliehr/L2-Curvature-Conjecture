import Curvature.Initial.Structure.Commutator
import Curvature.Initial.Structure.Sources
import Curvature.Initial.Structure.Motion
import Curvature.Initial.Structure.Hessian

/-!
# Divergence and the transport bracket

Lemma 53.5 (`st:x3-067:leaf-commutators`).
Subtract the action on the logarithm of the lapse from the
ambient divergence. On tangential extensions this is the
induced divergence. The transport bracket cancels the normal
derivative of the lapse.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem normal_divergence_correction {X : TangentField V M} (hp : p ∈ U)
    (hX : SmoothOn X U) (hx : ∀ q ∈ U, mvfderiv I u q (X q) = 0) :
    g p (D.metric.vectorDerivative X p (normal g u p)) (normal g u p) =
      act X (fun q => Real.log (lapse g u q)) p := by
  have H := (Real.hasDerivAt_log (D.lapse_pos hp).ne').hasFDerivAt
  have he := mfderiv_comp_apply p H.differentiableAt.mdifferentiableAt
    ((D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)) (X p)
  rw [mfderiv_eq_fderiv,H.fderiv] at he
  refine (D.normal_component D.open_set (Subset.refl _) hp hX hx).trans ?_
  rw [D.alpha_pair hp,D.proj_of_tangent (hx p hp),neg_mul,neg_neg,mul_comm]
  exact he.symm

end Curvature.Initial.LocalLevels.Data

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology Real

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {X : TangentField V M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

/-- Split the ambient trace into the intrinsic divergence and
the true normal derivative. Only a germ of the leaf section at
the selected point enters the argument. -/
theorem divergence_split (s : ℝ) (x : level U u s) (hX : SmoothOn X U) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ Y : TangentField Plane (level U u s), ContMDiffAt J (J).tangent ∞ (T% Y) x →
    (∀ᶠ z in 𝓝 x, D.incl s z (Y z) = X z.val) →
    D.ambientDiv X x.val = D.div s Y x +
      g x.val (D.metric.vectorDerivative X x.val (normal g u x.val)) (normal g u x.val) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro Y hY he
  let T := (D.metric.vectorDerivative X x.val).toLinearMap
  let A := (D.metric.flat x.val).toLinearMap.comp T
  let B := ((D.riemannian s).vectorDerivative Y x).toLinearMap
  have ha : (D.metric.flat x.val).symm.toLinearMap.comp A = T :=
    LinearMap.ext fun _ => (D.metric.flat x.val).symm_apply_apply _
  have hb (v w) : A (D.incl s x v) (D.incl s x w) = D.gamma s x (B v) w := by
    change g x.val (D.metric.vectorDerivative X x.val (D.incl s x v)) (D.incl s x w) = _
    have hd := (hX.contMDiffAt (D.open_set.mem_nhds x.property.1)).mdifferentiableAt (by simp)
    rw [D.tangent_extension s x Y hY X hd he,map_sub,map_smul,sub_apply,smul_apply,
      (D.tangent_normal s x _).mp ⟨w,rfl⟩,smul_zero,sub_zero]
    rfl
  have h := D.trace_split s x A B hb
  rw [ha] at h
  exact h

end Curvature.Initial.LocalLevels.Data

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Curvature.Initial.LocalLevels.Data
open Atlas

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {X : TangentField V M}

local notation "I" => 𝓘(ℝ,V)
local notation "Z" => transport g u
local notation "L" => (fun r => Real.log (lapse g u r))

def adjustedDiv (X : TangentField V M) (p : M) := D.ambientDiv X p - act X L p

theorem ambientDiv_diff_at (hp : p ∈ U) (hX : SmoothOn X U) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (D.ambientDiv X) p := by
  letI := FiniteDimensional.complete ℝ V
  let χ := chartAt V p
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hc : p ∈ χ.source := mem_chart_source V p
  have he : D.ambientDiv X =ᶠ[𝓝 p] Coordinate.div (coefficients χ g) (vectorCoords χ X) ∘ χ := by
    filter_upwards [D.open_set.eventually_mem hp,χ.open_source.eventually_mem hc] with q hq hq'
    exact D.ambientDiv_coords hχ hq' hq hX
  have hv := (vectorCoords_regularAt_iff hχ hc (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mpr
    (hX.contMDiffAt (D.open_set.mem_nhds hp))
  have hg := ((D.metric.toSmoothMetric.chart_metric hχ).smooth_christoffel.contDiffAt
    (χ.open_target.mem_nhds (χ.map_source hc))).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (Coordinate.div (coefficients χ g) (vectorCoords χ X)) (χ p) :=
    Chart.traceL.differentiableAt.comp _
      (((hv.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).add
        (hg.clm_apply (hv.differentiableAt (by simp))))
  exact (hd.mdifferentiableAt.comp p
    ((contMDiffAt_of_mem_maximalAtlas hχ hc).mdifferentiableAt (by simp))).congr_of_eventuallyEq he

include D in
private theorem transport_log (hp : p ∈ U) : act Z L p = q g u p := by
  have hf := (D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have hl := Real.hasDerivAt_log (D.lapse_pos hp).ne'
  have he : mvfderiv I (Real.log ∘ lapse g u) p =
      (lapse g u p)⁻¹ • mvfderiv I (lapse g u) p := by
    rw [mvfderiv,mfderiv_comp _ hl.differentiableAt.mdifferentiableAt hf,
      mfderiv_eq_fderiv,hl.hasFDerivAt.fderiv]
    ext v
    change mvfderiv I (lapse g u) p v * (lapse g u p)⁻¹ =
      (lapse g u p)⁻¹ * mvfderiv I (lapse g u) p v
    exact mul_comm _ _
  change mvfderiv I (Real.log ∘ lapse g u) p (lapse g u p • normal g u p) = _
  rw [he,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ (D.lapse_pos hp).ne']
  rfl

theorem adjustedDiv_transport (hp : p ∈ U) (hX : SmoothOn X U) :
    act Z (D.adjustedDiv X) p - D.adjustedDiv (mlieBracket I Z X) p = act X D.c p := by
  have hs : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ L U := by
    intro r hr
    exact ((Real.contDiffAt_log.mpr (D.lapse_pos hr).ne').comp_contMDiffAt
      (D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hr))).contMDiffWithinAt
  have hd {Y : TangentField V M} (hY : SmoothOn Y U) (A : TangentField V M) :
      act A (D.adjustedDiv Y) p = act A (D.ambientDiv Y) p - act A (act Y L) p := by
    have hh := ((Optical.smooth_action D.metric.toSmoothMetric D.open_set hY hs).contMDiffAt
      (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
    change mvfderiv I (fun r => D.ambientDiv Y r - act Y L r) p (A p) = _
    rw [mvfderiv_fun_sub (D.ambientDiv_diff_at hp hY) hh,sub_apply]
    rfl
  have he : D.adjustedDiv Z =ᶠ[𝓝 p] D.c := by
    filter_upwards [D.open_set.eventually_mem hp] with r hr
    rw [adjustedDiv,D.ambientDiv_transport hr,D.transport_log hr,add_sub_cancel_right]
  have hc : act X (D.adjustedDiv Z) p = act X D.c p :=
    DFunLike.congr_fun (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))) (X p)
  have hb : act (mlieBracket I Z X) L p = act Z (act X L) p - act X (act Z L) p :=
    bracket_action D.open_set hp (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      ((D.smooth_transport.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hX.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp))
  rw [← hc,hd D.smooth_transport,hd hX,adjustedDiv,D.ambientDiv_bracket hp D.smooth_transport hX,hb]
  ring

end Curvature.Initial.LocalLevels.Data

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology Real

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {X : TangentField V M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem adjusted_divergence (s : ℝ) (x : level U u s) (hX : SmoothOn X U)
    (hx : ∀ q ∈ U, mvfderiv I u q (X q) = 0) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ Y : TangentField Plane (level U u s), ContMDiffAt J (J).tangent ∞ (T% Y) x →
    (∀ᶠ z in 𝓝 x, D.incl s z (Y z) = X z.val) →
    D.adjustedDiv X x.val = D.div s Y x := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro Y hY he
  rw [adjustedDiv,D.divergence_split s x hX Y hY he,
    D.normal_divergence_correction x.property.1 hX hx,add_sub_cancel_right]

theorem adjusted_gradient {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hp : p ∈ U) :
    D.adjustedDiv (dP g u f) p = D.levelLaplace f p := by
  let s := u p
  let x : level U u s := ⟨p,hp,rfl⟩
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite J x
  let Y := D.grad s (f ∘ Subtype.val)
  have hF : ContMDiffOn J 𝓘(ℝ,ℝ) ∞ (f ∘ (Subtype.val : level U u s → M)) univ :=
    hf.comp (D.embedded s).inclusion_smooth.contMDiffOn (fun z _ => z.property.1)
  have hY := (Optical.smooth_gradient (D.riemannian s).toSmoothMetric isOpen_univ
    hF).contMDiffAt (x := x) univ_mem
  have he := D.adjusted_divergence s x (D.smooth_dP hf) (fun q hq => D.proj_tangent hq _)
    Y hY (.of_forall fun z => D.grad_eq_proj s hf z)
  refine he.trans (Eq.trans ?_ (D.levelLaplace_eq s f x).symm)
  rw [leafLaplace,tensor_trace (D.riemannian s)]
  apply congrArg (LinearMap.trace ℝ _)
  apply LinearMap.ext
  intro v
  apply (D.riemannian s).nondegenerate x
  ext w
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,(D.riemannian s).sharp_apply,
    Optical.bilinear_apply]
  exact (D.leaf_hessian_value s hf x v w).symm

end Curvature.Initial.LocalLevels.Data
