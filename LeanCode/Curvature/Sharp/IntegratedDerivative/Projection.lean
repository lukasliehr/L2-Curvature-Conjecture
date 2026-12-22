import Curvature.Sharp.IntegratedDerivative.Identification

/-!
# Projection of the integrated derivative

At a fixed time, the product of truncated input slices converges in
the L¹ Bochner integral by domination by the two original L² lengths.
The projection is taken after this limit. No uniformity in the norm
of the L¹ to L² projector is required.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp.IntegratedDerivative
open Fourier.ProductL2 (slice)
open Fourier.TimeSlices (interval_eq)
open ProductEnvelope (Plane multiply)
open DerivativeEnvelope (output)

variable {T t : ℝ} (C : Cutoff) (k : ℕ) (u w : Energy T ℂ)

def trunc (J : ℕ) (s : ℝ) :=
  multiply (projectLow C J (slice volume u.dt s)) (projectLow C J (w.value s))

theorem integrable_trunc (J : ℕ) : Integrable (trunc C u w J) (time T) :=
  memLp_one_iff_integrable.mp (multiply.memLp_of_bilin 1
    ((projectLow (E := ℂ) C J).comp_memLp' u.dt_slice_mem)
    ((projectLow (E := ℂ) C J).comp_memLp' w.value_mem))

private theorem product_limit {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (L : V →L[ℂ] V →L[ℂ] W)
    {f g : ℕ → V} {x y : V} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun J => L (f J) (g J)) atTop (𝓝 (L x y)) :=
  (L.continuous₂.tendsto (x,y)).comp (hf.prodMk_nhds hg)

set_option maxHeartbeats 550000 in
theorem limit (ht : t ∈ Icc 0 T) :
    Tendsto (fun J => ∫ s, trunc C u w J s ∂time t) atTop (𝓝 (G u w t)) := by
  let d (s : ℝ) := ‖multiply‖ * ‖slice volume u.dt s‖ * ‖w.value s‖
  have hd : Integrable d (time t) := by
    refine Integrable.mono_measure ?_ (time_le ht)
    exact (u.dt_slice_mem.norm.const_mul ‖multiply‖).integrable_mul w.value_mem.norm
  have h (x : Plane) (J : ℕ) : ‖projectLow C J x‖ ≤ ‖x‖ := by
    rw [projectLow_eq]
    exact project_sum_norm C _ _
  rw [G,interval_eq ht.1,← time_open]
  refine tendsto_integral_of_dominated_convergence d (fun J =>
    ((integrable_trunc C u w J).mono_measure (time_le ht)).1) hd
    (fun J => .of_forall fun s => ?_) (.of_forall fun s => ?_)
  · exact (multiply.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg multiply)) (h _ _)
        (norm_nonneg _) (mul_nonneg (norm_nonneg multiply) (norm_nonneg _)))
  · exact product_limit multiply (projectLow_tendsto C (slice volume u.dt s))
      (projectLow_tendsto C (w.value s))

theorem expansion (J : ℕ) (s : ℝ) :
    output C k (trunc C u w J s) =
      ∑ l ∈ Finset.range (J+1), ∑ m ∈ Finset.range (J+1),
        DerivativeEnvelope.B C k l m (slice volume u.dt s) (w.value s) := by
  rw [trunc,projectLow_eq,projectLow_eq,map_sum multiply,sum_apply]
  simp only [map_sum,DerivativeEnvelope.B_apply]

theorem finite (ht : t ∈ Icc 0 T) (J : ℕ) :
    output C k (∫ s, trunc C u w J s ∂time t) =
      ∑ l ∈ Finset.range (J+1), ∑ m ∈ Finset.range (J+1),
        DerivativeEnvelope.P C k l m u w t := by
  have hi (l m : ℕ) := (DerivativeEnvelope.integrable C k l m u w).mono_measure (time_le ht)
  rw [← (output C k).integral_comp_comm ((integrable_trunc C u w J).mono_measure (time_le ht))]
  simp_rw [expansion,DerivativeEnvelope.P,interval_eq ht.1,← time_open]
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun m _ => hi l m))]
  exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ (fun m _ => hi l m)

theorem projection_limit (ht : t ∈ Icc 0 T) :
    Tendsto (fun J => ∑ l ∈ Finset.range (J+1), ∑ m ∈ Finset.range (J+1),
      DerivativeEnvelope.P C k l m u w t) atTop (𝓝 (output C k (G u w t))) :=
  (((output C k).continuous.tendsto _).comp (limit C u w ht)).congr (finite C k u w ht)

def path : Path T :=
  ⟨fun t => output C k (G u w t),
    ((output C k).continuous.comp_continuousOn (G_continuous u w)).restrict⟩

theorem path_bound :
    ‖path C k u w‖ₑ ≤
      ∑' l, ∑' m, 3 * DerivativeEnvelope.rate k l m * u.N C l * w.N C m := by
  rw [ContinuousMap.enorm_eq_iSup_enorm]
  refine iSup_le fun t => le_of_tendsto (projection_limit C k u w t.property).enorm
    (.of_forall fun J => ?_)
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum (fun l _ => ?_)).trans
    (ENNReal.sum_le_tsum _))
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum (fun m _ => ?_)).trans
    (ENNReal.sum_le_tsum _))
  exact DerivativeEnvelope.pointwise C k l m u w t.property

end Curvature.Sharp.IntegratedDerivative
