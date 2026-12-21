import Curvature.Calculus.LapseEnergy
import Curvature.Green.Acceleration.Bounds
import Curvature.Hilbert.NFIntrinsic.Packet
import Curvature.Hilbert.NFTensorBounds
import Curvature.Hilbert.Commuted.Jets

/-!
# Lapse energy at every time of a normal-flow family

The energy identity uses the original Borel volume. The first
covariant jet has exactly the length of the classical differential.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X volumeMeasure)
open Hilbert
open Tensor (Field RegularOn covariantDerivative)
local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace Family
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {a b base : ℝ} (F : Family A a b base)
    (t : ℝ) (ht : t ∈ Icc a b)
local notation "μ" => volumeMeasure (F.metric t ht)

theorem V_smooth : ContMDiff I ℝ₀ ∞ (F.V t ht) :=
  (F.metric t ht).smooth_tensor_square (F.k_regular t ht).coarea

theorem V_nonneg (x : M) : 0 ≤ F.V t ht x := sq_nonneg _

theorem V_one : eLpNorm (F.V t ht) 1 μ =
    (F.metric t ht).tensorL2 (Tensor.ofFormField (F.k t)) ^ 2 := by
  rw [eLpNorm_one_eq_lintegral_enorm,(F.metric t ht).tensorL2_formula,
    ← ENNReal.rpow_mul_natCast,show (1/2:ℝ) * ↑(2:ℕ) = 1 by norm_num,ENNReal.rpow_one]
  exact lintegral_congr_ae (ae_of_all _ fun x => Real.enorm_of_nonneg (F.V_nonneg t ht x))

theorem V_integrable : Integrable (F.V t ht) μ := by
  rw [← memLp_one_iff_integrable]
  refine ⟨(F.V_smooth t ht).continuous.aestronglyMeasurable,?_⟩
  rw [F.V_one t ht]
  exact ENNReal.pow_lt_top (F.k_two_finite t ht 0)

include ht in
theorem tendsto_n : Tendsto (F.n t) (cocompact M) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK,hl⟩ := F.normalized t ht ε hε
  filter_upwards [hK.compl_mem_cocompact] with x hx
  rw [dist_comm,Real.dist_eq]
  exact hl x hx

theorem energy : Green.LapseEnergy.Bounds (F.sobolev_at t ht) (F.n t) (F.V t ht) :=
  Green.classical_lapse_energy (F.sobolev_at t ht) (F.n_smooth t ht) (F.V_nonneg t ht)
    (F.V_integrable t ht) (fun x => (F.lapse t ht x).trans (mul_comm _ _)) (F.tendsto_n t ht)

theorem dn_two : eLpNorm ((F.metric t ht).differentialNorm (F.n t)) 2 μ ≤
    (F.metric t ht).tensorL2 (Tensor.ofFormField (F.k t)) := by
  have E := F.energy t ht
  have hb := E.energy.trans_le E.bound
  rw [F.V_one,ENNReal.toReal_pow] at hb
  exact (ENNReal.toReal_le_toReal E.derivative.2.ne (F.k_two_finite t ht 0).ne).mp
    (le_of_sq_le_sq hb ENNReal.toReal_nonneg)

theorem u_six : eLpNorm (F.u t) 6 μ ≤ ENNReal.ofReal F.S *
    (F.metric t ht).tensorL2 (Tensor.ofFormField (F.k t)) := by
  have E := F.energy t ht
  refine le_trans (b := ENNReal.ofReal F.S * eLpNorm ((F.metric t ht).differentialNorm (F.n t)) 2 μ)
    ?_ (mul_le_mul_right (F.dn_two t ht) _)
  rw [← ENNReal.ofReal_toReal E.derivative.2.ne,← ENNReal.ofReal_mul F.S_nonneg]
  exact (ENNReal.ofReal_toReal E.value.2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal E.sobolev)

theorem n_one_eq (x : M) :
    (F.metric t ht).tensorNorm (Commuted.jet (F.metric t ht) (F.n t) 1 x) =
      (F.metric t ht).differentialNorm (F.n t) x := by
  rw [← Green.Acceleration.length_eq,← Bochner.df_norm (F.metric t ht) (F.n_smooth t ht)
    Initial.basis]
  exact (Real.sqrt_sq (show 0 ≤ (F.metric t ht).tensorNorm
    (Commuted.jet (F.metric t ht) (F.n t) 1 x) from Real.sqrt_nonneg _)).symm

theorem n_one : (F.metric t ht).tensorL2 (Commuted.jet (F.metric t ht) (F.n t) 1) ≤
    ENNReal.ofReal (F.Q 0) := by
  simp_rw [IsRiemannian.tensorL2,F.n_one_eq t ht]
  exact (F.dn_two t ht).trans (F.k_two t ht 0)

end Family
end Curvature.ClassicalLapse
