import Curvature.Geometry.MaximalSlab.Geometry
import Curvature.Harmonic.RicciScaling

/-!
# Intrinsic slice scaling on a fixed carrier

The scaled distance is used as an extended distance, also between
distinct components. Completeness, trace and volume radius therefore
need no connectedness or finiteness assumption.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Harmonic.LimitNotation (rescaled_metric)

local notation "S" => 𝓘(ℝ,X)
variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold S ∞ N]
    {G : BilinearField S N} (hg : IsRiemannian S G) {r : ℝ} (hr : 0 < r)
    (hh : IsRiemannian S ((r^2)⁻¹ • G))

include hr in
theorem complete_scale (hc : hg.LengthComplete) : hh.LengthComplete := by
  intro u hu
  apply hc
  intro ε hε
  obtain ⟨n,hn⟩ := hu (r⁻¹ * ε) (by positivity)
  refine ⟨n,fun i hi j hj => ?_⟩
  have H := hn i hi j hj
  rw [SpatialScaling.edist_scale hg hr hh,ENNReal.ofReal_mul (inv_pos.mpr hr).le,
    ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne'
      ENNReal.ofReal_ne_top] at H
  exact H

private theorem trace_ortho (K : BilinearField S N) {p : N} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ (TangentSpace S p))
    (hb : Observer.OrthoFrame (G p).toBilinForm b) :
    Initial.trace hg K p = ∑ i, K p (b i) (b i) := by
  rw [Initial.trace_components _ _ b,Initial.inverseGram]
  have he : (Matrix.of fun i j => hg.flat p (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb i j
  rw [he,Matrix.inv_eq_left_inv (Matrix.one_mul _)]
  simp [Matrix.one_apply]

include hr in
theorem trace_scale (K : BilinearField S N) (p : N) :
    Initial.trace hh (r⁻¹ • K) p = r * Initial.trace hg K p := by
  obtain ⟨b,hb⟩ := hg.exists_ortho p
  let c := b.unitsSMul (fun _ => Units.mk0 r hr.ne')
  have he (i) : c i = r • b i := by
    unfold c
    rw [Basis.unitsSMul_apply]
    rfl
  have hc : Observer.OrthoFrame (((r^2)⁻¹ • G) p).toBilinForm c := by
    intro i j
    rw [he,he]
    exact (Observer.scaled_pair (G p).toBilinForm hr _ _).trans (hb i j)
  rw [trace_ortho hh _ c hc,trace_ortho hg _ b hb,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,Pi.smul_apply,smul_apply,smul_apply,map_smul (K p),smul_apply,map_smul]
  simp only [smul_eq_mul]
  field_simp

include hr in
theorem one_norm_scale {p : N} (v : Tensor (TangentSpace S p) 0 1) :
    hh.tensorNorm v = r * hg.tensorNorm v := by
  simpa only [pow_one] using Scaling.tensorNorm_scale hg hr hh v

include hr in
theorem second_norm_scale {p : N} (K : Tensor (TangentSpace S p) 0 2) :
    hh.tensorNorm (r⁻¹ • K) = r * hg.tensorNorm K := by
  have he := Harmonic.LimitNotation.rescaled_tensorNorm hg hr K (inv_nonneg.mpr hr.le)
  rw [show r⁻¹ * r ^ 2 = r by field_simp] at he
  exact he

variable [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

include hr in
theorem radius_scale (R : ℝ) : volumeRadius hh R = volumeRadius hg (r*R) := by
  have he (p : N) (ρ : ℝ) (hρ : 0 < ρ) :
      volumeMeasure hh (hh.spatialBall p ρ) / ENNReal.ofReal (ρ^3) =
        volumeMeasure hg (hg.spatialBall p (r*ρ)) / ENNReal.ofReal ((r*ρ)^3) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm,mul_comm _ (ENNReal.ofReal ((r*ρ)^3))⁻¹,
      ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < ρ^3),
      ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (r*ρ)^3)]
    exact Harmonic.normalized_volume_scale hg hr p hρ
  unfold volumeRadius
  refine iInf_congr fun p => le_antisymm (le_iInf fun ρ => ?_) (le_iInf fun ρ => ?_)
  · have hρ := div_pos ρ.property.1 hr
    have hu : ρ.val / r ∈ Ioc 0 R := ⟨hρ,(div_le_iff₀ hr).mpr
      (by rw [mul_comm R r]; exact ρ.property.2)⟩
    refine iInf_le_of_le (⟨_,hu⟩ : Ioc 0 R) ?_
    dsimp only
    rw [he _ _ hρ,mul_div_cancel₀ _ hr.ne']
  · have hu : r*ρ.val ∈ Ioc 0 (r*R) :=
      ⟨mul_pos hr ρ.property.1,mul_le_mul_of_nonneg_left ρ.property.2 hr.le⟩
    refine iInf_le_of_le (⟨_,hu⟩ : Ioc 0 (r*R)) ?_
    exact (he _ _ ρ.property.1).ge

end Curvature.MaximalSlab
