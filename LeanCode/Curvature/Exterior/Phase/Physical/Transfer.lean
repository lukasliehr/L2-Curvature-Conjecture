import Curvature.Exterior.Phase.Chart.Basic
import Curvature.Exterior.Phase.Fields
import Curvature.Exterior.Phase.Powers

/-!
# Terminal chart estimates in the physical variables

Step 3 of `st:a16-exterior:phase`. All chart bounds are applied at
the same scaled time. The pullbacks recover the physical functions
before taking the Cartesian and covariant angular derivatives.
-/

open Filter Metric Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Exterior.Phase

open Angular (Sphere Space)
open Initial.CapArea (Frame)
open RoundJets (W Index U omega mixed length pullback)
open Weighted (degree)
open Sobolev (MultiIndex)

set_option synthInstance.maxSize 3072

variable {Λ R R₀ S t P ε : ℝ} {d : ScaledPhase Λ R R₀ S}
    {x : Space} {p : Sphere} {γ : MultiIndex 3} {k m : ℕ}

theorem mixed_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Space × Sphere → E) (x : Space) (b : Frame p) :
    length b (mixed F 0 0 x p) = ‖F (x,p)‖ := by
  simp only [mixed,Sobolev.coordinateDirections_zero,Sobolev.directional,length,
    RoundJets.joint,RoundJets.angular_zero]
  simp [Real.sqrt_sq (norm_nonneg _)]

namespace Chart.Bounds

variable (h : Chart.Bounds d m P ε) (ht : t ∈ Icc 0 S) (hx : R⁻¹ • x ∈ ScaledPhase.B)
include h ht hx

theorem small_physical (p : Sphere) : ‖Phase.momentum d t (x,p)‖ ≤ 1/4 := by
  obtain ⟨c,z,hz,rfl⟩ := RoundJets.cover p
  let w : W := WithLp.toLp 2 (R⁻¹ • x,z)
  have hs := d.unscaled_time ht
  have he := h.small c _ hs w ⟨hx,hz⟩
  rw [← pullback_momentum d hs c,mul_div_cancel₀ _ d.scale_pos.ne'] at he
  change ‖Phase.momentum d t (R • R⁻¹ • x,omega c z)‖ ≤ _ at he
  rwa [smul_inv_smul₀ d.scale_pos.ne'] at he

theorem rho_length (hk : degree γ + k ≤ m) (b : Frame p) :
    length b (mixed (rho d t) γ k x p) ≤ roundCost m * (P*ε) / R^degree γ := by
  refine physical (smooth_rho d ht) d.scale_pos hx hk ?_ b
  intro c w hy hz
  have hs := d.unscaled_time ht
  have he := h.phase c _ hs w ⟨hy,hz⟩
  rwa [← pullback_rho d hs c,mul_div_cancel₀ _ d.scale_pos.ne'] at he

theorem lapse_length (hk : degree γ + k ≤ m) (b : Frame p) :
    length b (mixed (Phase.lapse d t) γ k x p) ≤ roundCost m * (P*ε) / R^degree γ := by
  refine physical (smooth_lapse d ht) d.scale_pos hx hk ?_ b
  intro c w hy hz
  have hs := d.unscaled_time ht
  have he := h.lapse c _ hs w ⟨hy,hz⟩
  rwa [← pullback_lapse d hs c,mul_div_cancel₀ _ d.scale_pos.ne'] at he

theorem momentum_length (hk : degree γ + k ≤ m) (b : Frame p) :
    length b (mixed (Phase.momentum d t) γ k x p) ≤ roundCost m * (P*ε/R) / R^degree γ := by
  refine physical (smooth_momentum d ht) d.scale_pos hx hk ?_ b
  intro c w hy hz
  have hs := d.unscaled_time ht
  have he := h.momentum c _ hs w ⟨hy,hz⟩
  rwa [← pullback_momentum d hs c,mul_div_cancel₀ _ d.scale_pos.ne'] at he

end Chart.Bounds

namespace Chart.Extras

variable (h : Chart.Extras d P ε) (ht : t ∈ Icc 0 S) (hx : R⁻¹ • x ∈ ScaledPhase.B)
include h ht hx

theorem wave_length (hm : WaveFormula.Maximal d) (hk : degree γ + k ≤ 4) (b : Frame p) :
    length b (mixed (Phase.wave d t) γ k x p) ≤ roundCost 4 * (P*ε/R) / R^degree γ := by
  refine physical (smooth_wave d hm ht) d.scale_pos hx hk ?_ b
  intro c w hy hz
  have hs := d.unscaled_time ht
  have he := h.wave c _ hs w ⟨hy,hz⟩
  rwa [← pullback_wave d hs c,mul_div_cancel₀ _ d.scale_pos.ne'] at he

theorem contrast_length (hk : k ≤ 1) (b : Frame p) :
    length b (mixed (normal d t) 0 k x p) ≤ roundCost 1 * (P*ε/R) := by
  have hγ : degree (0 : MultiIndex 3) + k ≤ 1 := by simpa using hk
  have he := physical (smooth_normal d ht) d.scale_pos hx hγ (A := P*ε/R) (p := p)
  have hjet (c : Index) (w : W) (hy : w.fst ∈ ScaledPhase.B) (hz : w.snd ∈ U) :
      Optical.JetProducts.jet 1 (pullback c (scaled R (normal d t))) w ≤ P*ε/R := by
    have hs := d.unscaled_time ht
    have h' := h.contrast c _ hs w ⟨hy,hz⟩
    rwa [← pullback_normal d hs c,mul_div_cancel₀ _ d.scale_pos.ne'] at h'
  simpa using he hjet b

end Chart.Extras
end Curvature.Exterior.Phase
