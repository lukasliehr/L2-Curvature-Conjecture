import Curvature.Initial.Annulus.Defects
import Curvature.Initial.PacketSobolev.Fourier
import Curvature.Sobolev.WeightedEmbedding

/-!
# Cartesian metric errors in the real Fourier norm

Use the isometric nine-entry array to transport each derivative
in the normalized-data estimate. Its H² norm is the one used
in the scalar packet, with the complex inclusion and unitary transform.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.AuxiliaryMetric
open Annulus (CutoffInput Parameters)
open Annulus.Defects (Conclusion comparison)
open Extension.Classical (Choices Setup MatArray Matrix3 entries)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form)
open Sobolev (classicalGradient)
open PacketInput (H2real)
open DiagonalCaps (H1real)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open Sobolev (directional)
open Weighted (unweightedNorm)

def metricError (g : Field) (x : Ambient) : MatArray :=
  entries.symm (g x - 1)

def pack : Matrix3 →L[ℝ] MatArray := entries.symm.toLinearMap.toContinuousLinearMap

theorem pack_norm (A : Matrix3) : ‖pack A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Extension.Classical.matrix_length_sq,frobenius_norm_sq]
  rfl

theorem metricError_norm (g : Field) (x : Ambient) : ‖metricError g x‖ = ‖g x - 1‖ :=
  pack_norm _

theorem metricError_smooth {g : Field} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (metricError g) :=
  pack.contDiff.comp (hg.sub contDiff_const)

theorem packed {g : Field} (hg : ContDiff ℝ ∞ g) (l : List Ambient) :
    directional l (pack ∘ g) = pack ∘ directional l g ∧ ContDiff ℝ ∞ (directional l g) := by
  induction l with
  | nil => exact ⟨rfl,hg⟩
  | cons v l ih =>
    refine ⟨?_,(ih.2.fderiv_right (by simp)).clm_apply contDiff_const⟩
    funext x
    rw [directional,ih.1]
    exact DFunLike.congr_fun (pack.hasFDerivAt.comp x
      (ih.2.differentiable (by simp) x).hasFDerivAt).fderiv v

theorem unweighted_eq {g : Field} (hg : ContDiff ℝ ∞ g) :
    unweightedNorm ⊤ 2 (metricError g) = unweightedNorm ⊤ 2 (fun x => g x - 1) := by
  have ha := hg.sub (contDiff_const (c := (1:Matrix3)))
  have hb := metricError_smooth hg
  rw [unweightedNorm,unweightedNorm]
  refine congrArg (· ^ (1/2:ℝ)) (Finset.sum_congr rfl fun α _ => ?_)
  have hα := Weighted.mem_indices.mp α.property
  have h₁ := Weighted.derivative_classical (Ω := ⊤)
    (ha.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hα
  have h₂ := Weighted.derivative_classical (Ω := ⊤)
    (hb.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hα
  rw [eLpNorm_congr_ae h₁,eLpNorm_congr_ae h₂,Mixed.derivs_axis,Mixed.derivs_axis]
  have he : metricError g = pack ∘ (fun x => g x - 1) := rfl
  rw [he,(packed ha _).1]
  exact congrArg (· ^ 2) (eLpNorm_congr_norm_ae (.of_forall fun x => pack_norm _))

theorem fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Ambient → E} (hf : ContDiff ℝ ∞ f)
    (hb : unweightedNorm ⊤ 2 f < ⊤) :
    H2real f ≤ 4 * unweightedNorm ⊤ 2 f := by
  have hm : Weighted.MemSobolev ⊤ 2 f :=
    ⟨Weighted.classical_localSobolev
      (hf.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)),hb⟩
  obtain ⟨u,hu,_,hh⟩ := hm.exists_realSpace
  have hv : ‖u‖ ≤ 4 * (unweightedNorm ⊤ 2 f).toReal := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact hh
  have he := ENNReal.ofReal_le_ofReal hv
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal hb.ne,
    ofReal_norm] at he
  rw [PacketSobolev.h2_eq u hu]
  exact he

variable {c : Choices} {S : Setup c} {p : Parameters S} {C : ℝ} {T : ℕ → ℝ}
    {D : CutoffInput p}
local notation "ε" => D.d.η.toReal

theorem metric_sup (h : Conclusion D C T) :
    Bounds.sup (metricError D.g) ≤ ENNReal.ofReal (C * ε) := by
  have hh : Annulus.Preparation.sup D.g ≤ ENNReal.ofReal (C * ε) :=
    le_self_add.trans (le_self_add.trans h.preparation)
  rw [Annulus.Preparation.sup,← Sobolev.continuous_sup_eq_eLpNorm
    (show Continuous (fun x => D.g x - 1) from D.smooth_metric.continuous.sub continuous_const)] at hh
  simpa only [Bounds.sup,← ofReal_norm,metricError_norm] using hh

theorem metric_h2 (h : Conclusion D C T) :
    H2real (metricError D.g) ≤ ENNReal.ofReal (4 * C * ε) := by
  have he : unweightedNorm ⊤ 2 (metricError D.g) ≤ ENNReal.ofReal (C * ε) := by
    rw [unweighted_eq D.smooth_metric]
    exact le_add_self.trans (le_self_add.trans h.preparation)
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  exact (fourier (metricError_smooth D.smooth_metric) (he.trans_lt ENNReal.ofReal_lt_top)).trans
    (mul_le_mul_right he _)

end Curvature.Initial.AuxiliaryMetric
