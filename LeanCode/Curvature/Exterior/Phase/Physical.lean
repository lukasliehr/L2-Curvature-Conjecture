import Curvature.Exterior.Phase.Physical.Transfer
import Curvature.Exterior.PhaseInput
import Curvature.Exterior.PhaseScales

/-!
# Physical estimates for the affine exterior phase

Proposition 70.35 (`st:a16-exterior:phase`). The five fields are
fixed before selecting the dyadic annulus. Each spatial multi-index
costs its own power of the radius, and the lengths use the round
metric on all angular slots. The wave is the physical scalar wave
with its limiting values at the two time caps.
-/

open Set
noncomputable section

namespace Curvature.Exterior.Phase

open Angular (Sphere Space)
open Initial.CapArea (Frame)
open Optical.NormalData (Family)
open RoundJets (mixed length)
open Weighted (degree)
open Sobolev (MultiIndex)
open PhaseScales (one_le_radius terminal enlarged_eq)

set_option synthInstance.maxSize 3072

variable {p : Parameters} {η R₀ : ℝ} {f : Fields} {u : Family}
    (d : Input p η f) (hu : PhaseInput f R₀ u)

/-- The unit-scale presentation of the original data. -/
abbrev original : ScaledPhase p.Λ 1 R₀ f.S := d.phase hu le_rfl

theorem scale_independent {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    rho (d.phase hu hR) t = rho (original d hu) t ∧
    lapse (d.phase hu hR) t = lapse (original d hu) t ∧
    momentum (d.phase hu hR) t = momentum (original d hu) t ∧
    wave (d.phase hu hR) t = wave (original d hu) t ∧
    normal (d.phase hu hR) t = normal (original d hu) t :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Main pair and momentum estimates at the requested order. -/
structure Pointwise (j m : ℕ) (C : ℝ) : Prop where
  bounds : ∀ t ∈ Icc 0 f.S, ∀ x : Space, 7*radius j/8 ≤ ‖x‖ → ‖x‖ ≤ 9*radius j/4 →
    ∀ ω : Sphere, ∀ b : Frame ω, ∀ γ : MultiIndex 3, ∀ k : ℕ, degree γ + k ≤ m →
      length b (mixed (rho (original d hu) t) γ k x ω) +
        length b (mixed (lapse (original d hu) t) γ k x ω) ≤
          C * (radius j)^(-(1/2:ℝ) - (degree γ:ℝ)) * enlargedEnvelope η f.e j ∧
      length b (mixed (momentum (original d hu) t) γ k x ω) ≤
          C * (radius j)^(-(3/2:ℝ) - (degree γ:ℝ)) * enlargedEnvelope η f.e j
  small : ∀ t ∈ Icc 0 f.S, ∀ x : Space, 7*radius j/8 ≤ ‖x‖ → ‖x‖ ≤ 9*radius j/4 →
    ∀ ω : Sphere, ‖Optical.NormalData.momentum u t x ω - ω.val‖ ≤ 1/4

/-- Both extras use the same coefficient at order six. -/
structure Additional (j : ℕ) (C : ℝ) : Prop where
  wave : ∀ t ∈ Icc 0 f.S, ∀ x : Space, 7*radius j/8 ≤ ‖x‖ → ‖x‖ ≤ 9*radius j/4 →
    ∀ ω : Sphere, ∀ b : Frame ω, ∀ γ : MultiIndex 3, ∀ k : ℕ, degree γ + k ≤ 4 →
      length b (mixed (Phase.wave (original d hu) t) γ k x ω) ≤
        C * (radius j)^(-(3/2:ℝ) - (degree γ:ℝ)) * enlargedEnvelope η f.e j
  contrast : ∀ t ∈ Icc 0 f.S, ∀ x : Space, 7*radius j/8 ≤ ‖x‖ → ‖x‖ ≤ 9*radius j/4 →
    ∀ ω : Sphere, ∀ b : Frame ω,
      length b (mixed (normal (original d hu) t) 0 0 x ω) +
        length b (mixed (normal (original d hu) t) 0 1 x ω) ≤
          C * (radius j)^(-(3/2:ℝ)) * enlargedEnvelope η f.e j

variable {j m : ℕ} {P C : ℝ}

include d in
private theorem envelope_nonneg (j : ℕ) : 0 ≤ enlargedEnvelope η f.e j :=
  add_nonneg (d.nonneg j) (by positivity)

theorem pointwise (hP : 0 ≤ P) (hc : mainCost m P ≤ C)
    (h : Chart.Bounds (d.phase hu (one_le_radius j)) m P (f.enlarged η j)) :
    Pointwise d hu j m C := by
  constructor
  · intro t ht x hl hr ω b γ k hk
    have hx := terminal j hl hr
    exact ⟨pair_bound (radius_pos j) (enlarged_eq f η j) (envelope_nonneg d j) hc
      (h.rho_length ht hx hk b) (h.lapse_length ht hx hk b),
      momentum_bound (radius_pos j) (enlarged_eq f η j) (envelope_nonneg d j) hP hc
        (h.momentum_length ht hx hk b)⟩
  · intro t ht x hl hr ω
    exact h.small_physical ht (terminal j hl hr) ω

theorem additional (hc : extraCost P ≤ C)
    (h : Chart.Extras (d.phase hu (one_le_radius j)) P (f.enlarged η j)) :
    Additional d hu j C := by
  constructor
  · intro t ht x hl hr ω b γ k hk
    exact wave_bound (radius_pos j) (enlarged_eq f η j) (envelope_nonneg d j) hc
      (h.wave_length ht (terminal j hl hr) (d.phase_maximal hu (one_le_radius j)) hk b)
  · intro t ht x hl hr ω b
    have hx := terminal j hl hr
    exact contrast_bound (radius_pos j) (enlarged_eq f η j) (envelope_nonneg d j) hc
      (h.contrast_length ht hx zero_le_one b) (h.contrast_length ht hx le_rfl b)

theorem Additional.contrast_value (h : Additional d hu j C) {t : ℝ} (ht : t ∈ Icc 0 f.S)
    {x : Space} (hl : 7*radius j/8 ≤ ‖x‖) (hr : ‖x‖ ≤ 9*radius j/4)
    {ω : Sphere} (b : Frame ω) :
    ‖normal (original d hu) t (x,ω)‖ + length b (mixed (normal (original d hu) t) 0 1 x ω) ≤
      C * (radius j)^(-(3/2:ℝ)) * enlargedEnvelope η f.e j := by
  rw [← mixed_zero _ x b]
  exact h.contrast t ht x hl hr ω b

end Curvature.Exterior.Phase
