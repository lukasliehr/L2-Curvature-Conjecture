import Curvature.Heat.Scale.Integral
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Strong convergence from the scalar error bound

Lemma 49.3. The symbols need not converge to the limiting
constant at zero. Multiplying the error by the coordinate
gives norm convergence, and the range of R is dense.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology ComplexOrder InnerProductSpace
noncomputable section

namespace Curvature.Heat.Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)
    (hi : Function.Injective R)
    {a b s t : ℝ}

open Interpolation (c c_pos)

theorem weighted_error (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    ‖(c s • (1 : C(Y,ℝ)) - g s n) * coord‖ ≤ c s - k s n endpoint := by
  have hn := (g_one hs n).symm.trans_le (g_le hs n endpoint)
  refine (ContinuousMap.norm_le _ (sub_nonneg.mpr hn)).mpr fun y => ?_
  change ‖(c s * 1 - g s n y) * (y:ℝ)‖ ≤ _
  rw [mul_one,mul_comm,Real.norm_of_nonneg (error_bound hs n y).1]
  exact (error_bound hs n y).2

theorem on_image (hs : s ∈ Ioo (0:ℝ) 1) (x : H) :
    Tendsto (fun n => hR.calculus (g s n) (R x)) atTop (𝓝 (c s • R x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hl : Tendsto (fun n => (c s - k s n endpoint) * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub (k_one_limit hs) :
      Tendsto (fun n => c s - k s n endpoint) atTop (𝓝 (c s - c s))).mul_const ‖x‖
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hl
  intro n
  let e := (c s • (1 : C(Y,ℝ)) - g s n) * coord
  have he : c s • R x - hR.calculus (g s n) (R x) = hR.calculus e x := by
    unfold e
    rw [map_mul,map_sub,map_smul,map_one,hR.calculus_coord]
    rfl
  rw [norm_sub_rev,he]
  exact (ContinuousLinearMap.le_of_opNorm_le _ ((hR.norm_calculus_le e).trans
    (weighted_error hs n)) x)

theorem g_norm (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) : ‖hR.calculus (g s n)‖ ≤ c s := by
  refine (hR.norm_calculus_le _).trans ((ContinuousMap.norm_le _ (c_pos hs).le).mpr fun y => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ g s n y from g_nonneg hs n y)]
  exact g_le hs n y

include hi
theorem strong (hs : s ∈ Ioo (0:ℝ) 1) (x : H) :
    Tendsto (fun n => hR.calculus (g s n) x) atTop (𝓝 (c s • x)) := by
  let F : ℕ → H → H := fun n => hR.calculus (g s n)
  have he : Equicontinuous F := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous F (Real.toNNReal (c s))
    intro n
    exact (hR.calculus (g s n)).lipschitz.weaken
      (by simpa only [norm_toNNReal] using Real.toNNReal_le_toNNReal (g_norm hR hs n))
  have hd : DenseRange R := power_one hR ▸ dense hR hi
    (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩)
  have hh : Continuous (fun x : H => c s • x) := continuous_const.smul continuous_id
  refine (he x).tendsto_of_mem_closure (s := Set.range R)
    (f := fun z => c s • z) hh.continuousWithinAt ?_ (hd x)
  rintro _ ⟨y,rfl⟩
  exact on_image hR hs y

end Curvature.Heat.Scale
