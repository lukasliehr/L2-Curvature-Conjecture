import Curvature.Initial.Structure.Normal
import Curvature.Initial.Structure.Hessian.Evaluation
import Curvature.Initial.LevelData.Traces

/-!
# Lie derivative of the level metric

For `st:x3-067:leaf-commutators`, the lapse times the unit normal
advances the level parameter at unit speed. Its Lie brackets with
leaf-tangent fields are tangent. On the tangent slots the metric
variation is twice the lapse times the second form.
-/

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U W : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {X Y : TangentField V M}

local notation "I" => 𝓘(ℝ,V)
local notation "N" => normal g u

def transport (g : BilinearField I M) (u : M → ℝ) : TangentField V M :=
  lapse g u • normal g u

def B : BilinearField I M := lapse g u • D.theta

def c (p : M) : ℝ := lapse g u p * D.mean p

def raisedB (p : M) : Module.End ℝ (TangentSpace I p) := lapse g u p • D.shape p

theorem B_apply (p : M) (v w : TangentSpace I p) :
    D.B p v w = lapse g u p * D.theta p v w := rfl

theorem raisedB_lower (p : M) (v w : TangentSpace I p) :
    g p (D.raisedB p v) w = D.B p v w := by
  change g p (lapse g u p • D.shape p v) w = _
  rw [map_smul,smul_apply,smul_eq_mul,D.shape_lower,D.B_apply]

theorem B_symm (hp : p ∈ U) (v w : TangentSpace I p) : D.B p v w = D.B p w v := by
  rw [D.B_apply,D.B_apply,D.theta_symm hp]

theorem B_trace (p : M) : LinearMap.trace ℝ _ (D.raisedB p) = D.c p := by
  rw [raisedB,map_smul,smul_eq_mul]
  rfl

theorem B_leaf_trace (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    LinearMap.trace ℝ _ (lapse g u x.val • (D.hypersurface s).shape x) = D.c x.val := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  rw [map_smul,smul_eq_mul,c,D.mean_eq s x]
  rfl

local notation "Z" => transport g u

include D in
theorem smooth_transport : SmoothOn Z U := D.smooth_lapse.smul_section D.smooth_normal

include D in
theorem transport_level (hp : p ∈ U) : act Z u p = 1 := by
  change mvfderiv I u p (lapse g u p • N p) = 1
  rw [map_smul,smul_eq_mul,D.differential hp,D.unit hp,mul_one,
    mul_inv_cancel₀ (D.lapse_pos hp).ne']

include D in
theorem transport_bracket (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : SmoothOn X W) (hx : ∀ q ∈ W, mvfderiv I u q (X q) = 0) :
    mvfderiv I u p (mlieBracket I Z X p) = 0 := by
  have he : act X u =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    (ho.eventually_mem hp).mono fun _ hq => hx _ hq
  have hz : act Z u =ᶠ[𝓝 p] fun _ => (1:ℝ) :=
    (D.open_set.eventually_mem (hw hp)).mono fun _ hq => D.transport_level hq
  rw [Atlas.bracket_action ho hp ((D.smooth.mono hw).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    ((D.smooth_transport.contMDiffAt (D.open_set.mem_nhds (hw hp))).mdifferentiableAt (by simp))
    ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))]
  change act Z (act X u) p - act X (act Z u) p = 0
  unfold act at *
  unfold mvfderiv at he hz ⊢
  rw [he.mfderiv_eq,hz.mfderiv_eq,mfderiv_const,mfderiv_const]
  exact sub_self _

theorem B_hessian (hp : p ∈ U) {v w : TangentSpace I p}
    (hv : mvfderiv I u p v = 0) (hw : mvfderiv I u p w = 0) :
    D.B p v w = lapse g u p ^ 2 * Tensor.evaluate Fin.elim0 ![v,w] (D.hessian u p) := by
  rw [D.B_apply,D.theta_apply,D.proj_of_tangent hv,D.proj_of_tangent hw,
    D.normal_pair hp,hw,D.hessian_value D.smooth hp]
  ring

theorem transport_pair (hp : p ∈ U) (X : TangentField V M) {w : TangentSpace I p}
    (hx : mvfderiv I u p (X p) = 0) (hw : mvfderiv I u p w = 0) :
    g p (D.metric.toSmoothMetric.cov X Z p) w = D.B p (X p) w := by
  rw [transport,D.metric.toSmoothMetric.cov_leibniz X
    ((D.smooth_normal.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp))
    ((D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)),
    map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,(D.normal_iff hp _).mpr hw,
    smul_zero,zero_add,smul_eq_mul,D.B_apply,← D.shape_lower,← D.derivative_normal_tangent hp hx]
  rfl

theorem lie_metric (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : SmoothOn X W) (hY : SmoothOn Y W)
    (hx : mvfderiv I u p (X p) = 0) (hy : mvfderiv I u p (Y p) = 0) :
    act Z (fun q => g q (X q) (Y q)) p =
      g p (mlieBracket I Z X p) (Y p) + g p (X p) (mlieBracket I Z Y p) +
        2 * D.B p (X p) (Y p) := by
  have hn := (D.smooth_transport.contMDiffAt (D.open_set.mem_nhds (hw hp))).mdifferentiableAt
    (by simp)
  have hv := (hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have ht := (hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [D.metric.toSmoothMetric.cov_compatible Z hv ht,
    ← D.metric.toSmoothMetric.cov_torsion hn hv,← D.metric.toSmoothMetric.cov_torsion hn ht,
    map_sub,map_sub,sub_apply,D.transport_pair (hw hp) X hx hy,
    D.metric.symm p (X p) (D.metric.toSmoothMetric.cov Y Z p),
    D.transport_pair (hw hp) Y hy hx,D.B_symm (hw hp) (Y p)]
  ring

end Curvature.Initial.LocalLevels.Data
