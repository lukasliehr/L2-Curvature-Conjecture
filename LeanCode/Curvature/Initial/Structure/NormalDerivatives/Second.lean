import Curvature.Initial.Structure.Motion
import Curvature.Initial.Structure.Reduction.Leaf.Ambient
import Curvature.Calculus.DirectionalProduct

/-!
# The lowered second derivative of the level normal

For `st:x3-067:normal-derivatives`, first differentiate the splitting
of the lowered first derivative into the second form and the product
of the normal and acceleration covectors. The connection corrections
on the two test fields cancel by metric compatibility.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U W : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {Y Z : TangentField V M}

local notation "I" => 𝓘(ℝ,V)
local notation "N" => normal g u

private theorem slots_form (T : BilinearField I M) (p : M) (v w : TangentSpace I p) :
    twoSlots (Tensor.ofFormField T) p v w = T p v w :=
  letI := tangent_finite I p
  Optical.bilinear_ofBilinear _ _ _

theorem regular_lowered_normal :
    Tensor.RegularOn (finBasis ℝ V) ∞
      (Tensor.ofFormField (fun q => (g q).comp (D.metric.vectorDerivative N q))) U := by
  apply Optical.regular_of_values _ D.open_set
  intro W ho hw X hX
  refine (Optical.smooth_pair D.metric.toSmoothMetric ho
    (D.metric.toSmoothMetric.cov_smooth ho (hX 0) (D.smooth_normal.mono hw)) (hX 1)).congr ?_
  intro r _
  letI := tangent_finite I r
  rw [Tensor.ofFormField,Optical.value_bilinear]
  rfl

private theorem form_action (T : BilinearField I M) (ho : IsOpen W) (hp : p ∈ W)
    (hT : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField T) W)
    (hY : SmoothOn Y W) (hZ : SmoothOn Z W) (x : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![x,Y p,Z p]
        (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
          (Tensor.ofFormField T) p) =
      mvfderiv I (fun q => T q (Y q) (Z q)) p x -
        T p (D.metric.vectorDerivative Y p x) (Z p) -
        T p (Y p) (D.metric.vectorDerivative Z p x) := by
  rw [D.derivative_twoSlots ho hp hT hY hZ x]
  simp only [slots_form]

private theorem lower_eq (hp : p ∈ U) (v w : TangentSpace I p) :
    g p (D.metric.vectorDerivative N p v) w =
      D.theta p v w + g p (N p) v * g p (D.alpha p) w := by
  rw [D.derivative_pair hp,D.metric.symm p v]

private theorem lower_act (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hY : SmoothOn Y W) (hZ : SmoothOn Z W) (x : TangentSpace I p) :
    mvfderiv I (fun r => g r (D.metric.vectorDerivative N r (Y r)) (Z r)) p x =
      mvfderiv I (fun r => D.theta r (Y r) (Z r)) p x +
      ((g p (D.metric.vectorDerivative N p x) (Y p) +
        g p (N p) (D.metric.vectorDerivative Y p x)) * g p (D.alpha p) (Z p) +
       g p (N p) (Y p) * (g p (D.metric.vectorDerivative D.alpha p x) (Z p) +
        g p (D.alpha p) (D.metric.vectorDerivative Z p x))) := by
  obtain ⟨X,_,rfl⟩ := prescribed p x
  let F := fun r => D.theta r (Y r) (Z r)
  let A := fun r => g r (N r) (Y r)
  let B := fun r => g r (D.alpha r) (Z r)
  have he : (fun r => g r (D.metric.vectorDerivative N r (Y r)) (Z r)) =ᶠ[𝓝 p] F + A * B :=
    (ho.eventually_mem hp).mono fun _ hr => D.lower_eq (hw hr) _ _
  have hd : mvfderiv I (fun r => g r (D.metric.vectorDerivative N r (Y r)) (Z r)) p =
      mvfderiv I (F + A * B) p := he.mfderiv_eq
  have hn := D.smooth_normal.mono hw
  have ha := D.smooth_alpha.mono hw
  have hA := Optical.smooth_pair D.metric.toSmoothMetric ho hn hY
  have hB := Optical.smooth_pair D.metric.toSmoothMetric ho ha hZ
  have hF : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ F W := by
    refine (smooth_test_pair ho (Optical.regular_mono (D.smooth_theta _) hw) hY hZ).congr ?_
    intro r _
    exact (slots_form D.theta r _ _).symm
  have dA : MDifferentiableAt I 𝓘(ℝ,ℝ) A p :=
    (hA.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have dB : MDifferentiableAt I 𝓘(ℝ,ℝ) B p :=
    (hB.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have dF := (hF.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have H := D.metric.toSmoothMetric.cov_compatible X
    ((hn.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  have K := D.metric.toSmoothMetric.cov_compatible X
    ((ha.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hZ.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  change mvfderiv I A p (X p) = _ at H
  change mvfderiv I B p (X p) = _ at K
  rw [hd,mvfderiv_add dF (dA.mul dB),add_apply,directional_product dA dB,H,K]
  rfl

theorem derivative_pair_second (hp : p ∈ U) (x y z : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![x,y,z]
      (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
        (Tensor.ofFormField (fun q => (g q).comp (D.metric.vectorDerivative N q))) p) =
    Tensor.evaluate Fin.elim0 ![x,y,z]
      (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
        (Tensor.ofFormField D.theta) p) +
      g p (D.metric.vectorDerivative N p x) y * g p (D.alpha p) z +
      g p (N p) y * g p (D.metric.vectorDerivative D.alpha p x) z := by
  obtain ⟨Y,hY,rfl⟩ := prescribed p y
  obtain ⟨Z,hZ,rfl⟩ := prescribed p z
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  have hy : SmoothOn Y (U ∩ (chartAt V p).source) := hY.mono inter_subset_right
  have hz : SmoothOn Z (U ∩ (chartAt V p).source) := hZ.mono inter_subset_right
  rw [D.form_action _ ho hm (Optical.regular_mono D.regular_lowered_normal inter_subset_left) hy hz,
    D.form_action _ ho hm (Optical.regular_mono (D.smooth_theta _) inter_subset_left) hy hz]
  simp only [ContinuousLinearMap.comp_apply]
  rw [D.lower_act ho inter_subset_left hm hy hz,
    D.lower_eq hp (D.metric.vectorDerivative Y p x) (Z p),
    D.lower_eq hp (Y p) (D.metric.vectorDerivative Z p x)]
  ring

end Curvature.Initial.LocalLevels.Data
