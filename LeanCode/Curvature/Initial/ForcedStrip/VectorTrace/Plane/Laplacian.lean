import Curvature.Initial.ForcedStrip.VectorTrace.Plane.Fourier

/-!
# Exact planar Laplacian identity

Proposition 49.20, `st:initial-angular:vector-trace-prop`. The two
diagonal entries of the very same Hessian supply the trace. Subtract
the trace from the value in H⁰ and use the exact Bessel weight.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Real Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Parabolic (Multiplier)
open Parabolic.Graph (Plane)
open Sobolev (axis weight symbol Hs)
open Norms (Horizontal Represents size)

namespace Planar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def Δ : Horizontal 2 →L[ℂ] Horizontal 0 := R 0 0 + R 1 1

private theorem modulus (ξ : Plane) :
    ‖(Parabolic.lambda ξ : ℂ)‖ = weight ξ ^ ((2:ℝ)-0) := by
  simpa only [zero_add] using Parabolic.lambda_modulus 0 ξ

private theorem shift_multiplier :
    Multiplier 2 0 (fun ξ : Plane => (Parabolic.lambda ξ : ℂ)) :=
  ⟨(Parabolic.lambda_multiplier 0 2).measurable, fun ξ => (modulus ξ).le⟩

def shift : Horizontal 2 →L[ℂ] Horizontal 0 := shift_multiplier.op ℂ

theorem shift_norm (v : Horizontal 2) : ‖shift v‖ = ‖v‖ :=
  shift_multiplier.norm_apply_eq modulus v

theorem shift_frequency (v : Horizontal 2) : (shift v).frequency =ᵐ[volume]
    fun ξ => (Parabolic.lambda ξ : ℂ) • v.frequency ξ :=
  shift_multiplier.frequency v

theorem symbol_sum (ξ : Plane) :
    (Parabolic.lambda ξ : ℂ) +
      (symbol [axis 0,axis 0] ξ + symbol [axis 1,axis 1] ξ) = 1 := by
  rw [symbol_pair,symbol_pair,Parabolic.lambda_eq,Sobolev.weight_sq_coordinates,Fin.sum_univ_two]
  push_cast
  ring

theorem shift_eq (v : Horizontal 2) :
    shift v = Hs.lower (by norm_num : (0:ℝ) ≤ 2) v - Δ v := by
  apply eq_sub_iff_add_eq.mpr
  apply Hs.frequency_ext
  refine (Hs.frequency_add _ _).trans (EventuallyEq.trans ?_ (Hs.frequency_lower _ v).symm)
  filter_upwards [shift_frequency v,Hs.frequency_add (R 0 0 v) (R 1 1 v),
    R_frequency 0 0 v,R_frequency 1 1 v] with ξ h₀ h₁ h₂ h₃
  change (shift v).frequency ξ + (R 0 0 v + R 1 1 v).frequency ξ = _
  rw [h₀,h₁,Pi.add_apply,h₂,h₃,← add_smul,← add_smul,symbol_sum,one_smul]

variable {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {v : Horizontal 2}
    (hv : Represents (fun y => (f y : ℂ)) v)

include hf hv

theorem trace_classical :
    ⇑(Hs.zeroEquiv 2 ℂ (Δ v)) =ᵐ[volume] fun y => ((laplacian f y : ℝ) : ℂ) := by
  change ⇑(Hs.zeroEquiv 2 ℂ (R 0 0 v + R 1 1 v)) =ᵐ[volume] _
  rw [map_add]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [R_classical hf hv 0 0,R_classical hf hv 1 1] with y h₀ h₁
  rw [Pi.add_apply,h₀,h₁,laplacian,Fin.sum_univ_two,Complex.ofReal_add]

theorem shift_classical :
    ⇑(Hs.zeroEquiv 2 ℂ (shift v)) =ᵐ[volume] fun y => ((f y - laplacian f y : ℝ) : ℂ) := by
  rw [shift_eq,map_sub]
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [Norms.physical (hv.lower (by norm_num : (0:ℝ) ≤ 2)),
    trace_classical hf hv] with y h₀ h₁
  rw [Pi.sub_apply,h₀,h₁,Complex.ofReal_sub]

theorem laplace_norm : eLpNorm (laplacian f) 2 volume = ‖Δ v‖ₑ :=
  value_norm (trace_classical hf hv)

theorem identity : size 2 (fun y => (f y : ℂ)) = eLpNorm (f - laplacian f) 2 volume := by
  rw [hv.size_eq,value_norm (f := f - laplacian f) (shift_classical hf hv),
    ← ofReal_norm,← ofReal_norm,shift_norm]

theorem lower : size 2 (fun y => (f y : ℂ)) ≤
    eLpNorm f 2 volume + eLpNorm (laplacian f) 2 volume := by
  rw [hv.size_eq,value_norm (f := f) (Norms.physical (hv.lower (by norm_num : (0:ℝ) ≤ 2))),
    laplace_norm hf hv,← ofReal_norm,← shift_norm v,shift_eq,ofReal_norm]
  exact enorm_sub_le

theorem upper (i j : Fin 2) : eLpNorm (partial₂ i j f) 2 volume ≤
    size 2 (fun y => (f y : ℂ)) := by
  rw [hv.size_eq,partial_norm hf hv]
  exact enorm_le_iff_norm_le.mpr (R_bound i j v)

end Planar

variable {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {v : Horizontal 3}
    (hv : Represents (fun y => (f y : ℂ)) v)
include hf hv

theorem plane_identity : size 2 (fun y => (f y : ℂ)) = eLpNorm (f - laplacian f) 2 volume :=
  Planar.identity hf (hv.lower (by norm_num : (2:ℝ) ≤ 3))

theorem plane_lower : size 2 (fun y => (f y : ℂ)) ≤
    eLpNorm f 2 volume + eLpNorm (laplacian f) 2 volume :=
  Planar.lower hf (hv.lower (by norm_num : (2:ℝ) ≤ 3))

theorem plane_upper (i j : Fin 2) : eLpNorm (partial₂ i j f) 2 volume ≤
    size 2 (fun y => (f y : ℂ)) :=
  Planar.upper hf (hv.lower (by norm_num : (2:ℝ) ≤ 3)) i j

end Curvature.Initial.ForcedStrip.VectorTrace
