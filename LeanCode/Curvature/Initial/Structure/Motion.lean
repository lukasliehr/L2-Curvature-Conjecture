import Curvature.Initial.Structure.Normal
import Curvature.Initial.LevelData
import Curvature.Geometry.GeometricCurvature

/-!
# The derivative of the shape operator along the normal

Lemma 49.9(c). Extend the first vector tangentially. Its normal
derivative has a normal component given by metric compatibility.
The curvature commutator uses the first argument of the mixed
operator for the outer derivative.
-/

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels
open Hypersurface
variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace Data
variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {W : Set M} {p : M} {X Y : TangentField V M}

local notation "N" => normal g u


theorem derivative_pair (hp : p ∈ U) (v w : TangentSpace I p) :
    g p (D.metric.toSmoothMetric.vectorDerivative N p v) w =
      D.theta p v w + g p v (N p) * g p (D.alpha p) w := by
  rw [D.derivative_normal hp,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,D.shape_lower]

theorem square_pair (hp : p ∈ U) {v : TangentSpace I p} (hv : mvfderiv I u p v = 0)
    (w : TangentSpace I p) :
    g p (D.metric.toSmoothMetric.vectorDerivative N p (D.metric.toSmoothMetric.vectorDerivative N p v)) w = D.thetaSq p v w := by
  rw [D.derivative_normal_tangent hp hv,
    D.derivative_normal_tangent hp (D.shape_tangent hp v),D.shape_lower,D.theta_symm hp,
    ← D.shape_lower,D.metric.symm,D.thetaSq_apply]

theorem normal_component (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : SmoothOn X W) (hx : ∀ q ∈ W, mvfderiv I u q (X q) = 0) :
    g p (D.metric.toSmoothMetric.cov N X p) (N p) = -g p (D.alpha p) (X p) := by
  have hn := (D.smooth_normal.contMDiffAt (D.open_set.mem_nhds (hw hp))).mdifferentiableAt
    (by simp)
  have he : (fun q => g q (X q) (N q)) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    (ho.eventually_mem hp).mono fun q hq =>
      (D.metric.symm q _ _).trans ((D.normal_iff (hw hq) _).mpr (hx q hq))
  have hz : act N (fun q => g q (X q) (N q)) p = 0 := by
    unfold act mvfderiv
    rw [he.mfderiv_eq,mfderiv_const]
    rfl
  rw [D.metric.toSmoothMetric.cov_compatible N ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)) hn,
    D.metric.symm p (X p)] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem normal_commute (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : SmoothOn X W) (w : TangentSpace I p) :
    g p (D.metric.toSmoothMetric.cov N (D.metric.toSmoothMetric.cov X N) p) w =
      - D.metric.toSmoothMetric.four p (N p) (X p) (N p) w + g p (D.metric.toSmoothMetric.vectorDerivative D.alpha p (X p)) w +
      g p (D.metric.toSmoothMetric.vectorDerivative N p (D.metric.toSmoothMetric.cov N X p)) w -
      g p (D.metric.toSmoothMetric.vectorDerivative N p (D.metric.toSmoothMetric.vectorDerivative N p (X p))) w := by
  have hn := D.smooth_normal.mono hw
  have ht := D.metric.toSmoothMetric.cov_torsion ((hn.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  have he := D.metric.toSmoothMetric.mixed_eq_commutator ho hn hX hn hp
  have hf := D.metric.toSmoothMetric.four_swap_last (p := p) (N p) (X p) (N p) w
  rw [D.metric.toSmoothMetric.lower_mixed (N p) (X p) w (N p),he] at hf
  have hb : D.metric.toSmoothMetric.cov (mlieBracket I N X) N p =
      D.metric.toSmoothMetric.vectorDerivative N p (D.metric.toSmoothMetric.cov N X p) -
      D.metric.toSmoothMetric.vectorDerivative N p (D.metric.toSmoothMetric.vectorDerivative N p (X p)) := by
    change D.metric.toSmoothMetric.vectorDerivative N p (mlieBracket I N X p) = _
    rw [← ht,map_sub]
    rfl
  rw [hb,map_sub,map_sub,map_sub,sub_apply,sub_apply,sub_apply] at hf
  change _ = _ + g p (D.metric.toSmoothMetric.cov X (D.metric.toSmoothMetric.cov N N) p) w + _ - _
  linarith only [hf]

theorem theta_normal_motion (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : SmoothOn X W) (hY : SmoothOn Y W) (hx : ∀ q ∈ W, mvfderiv I u q (X q) = 0) :
    act N (fun q => D.theta q (X q) (Y q)) p -
      D.theta p (D.metric.toSmoothMetric.cov N X p) (Y p) - D.theta p (X p) (D.metric.toSmoothMetric.cov N Y p) =
      - D.metric.toSmoothMetric.four p (N p) (X p) (N p) (Y p) +
      g p (D.metric.toSmoothMetric.vectorDerivative D.alpha p (X p)) (Y p) - D.thetaSq p (X p) (Y p) -
      g p (D.alpha p) (X p) * g p (D.alpha p) (Y p) := by
  have he : (fun q => D.theta q (X q) (Y q)) =ᶠ[𝓝 p]
      (fun q => g q (D.metric.toSmoothMetric.cov X N q) (Y q)) := by
    filter_upwards [ho.eventually_mem hp] with q hq
    rw [← D.shape_lower,← D.derivative_normal_tangent (hw hq) (hx q hq)]
    rfl
  have ha : act N (fun q => D.theta q (X q) (Y q)) p =
      act N (fun q => g q (D.metric.toSmoothMetric.cov X N q) (Y q)) p := by
    unfold act mvfderiv
    rw [he.mfderiv_eq]
    rfl
  have hz := D.metric.toSmoothMetric.cov_smooth ho hX (D.smooth_normal.mono hw)
  have ht : g p (D.metric.toSmoothMetric.cov X N p) (D.metric.toSmoothMetric.cov N Y p) = D.theta p (X p) (D.metric.toSmoothMetric.cov N Y p) := by
    rw [← D.shape_lower,← D.derivative_normal_tangent (hw hp) (hx p hp)]
    rfl
  rw [ha,D.metric.toSmoothMetric.cov_compatible N ((hz.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)),ht,
    D.normal_commute ho hw hp hX,D.square_pair (hw hp) (hx p hp),
    D.derivative_pair (hw hp),D.normal_component ho hw hp hX hx]
  ring

end Data
end Curvature.Initial.LocalLevels
