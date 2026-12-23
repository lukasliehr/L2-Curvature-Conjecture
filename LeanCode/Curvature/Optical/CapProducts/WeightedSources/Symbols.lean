import Curvature.Dispersive.Rays.Regularity
import Curvature.Optical.CapProducts.Symbols

/-!
# Smooth symbols and their derivatives along the own generators

For Lemmas `st:aggregation:phase` and `st:fd136-5:weighted-sources`. A symbol which is smooth in the
point and the angle up to the caps gives an amplitude with every tensor power `w^{⊗k}`, since at
each point it is bounded on the sphere. The derivative `(LG)_ω = L_ωG_ω` at a fixed angle of a
smooth symbol is smooth, and the cut weights `ιb^aτβ^n` are smooth symbols.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.FixedData
open ClosedData (coords)
open PhaseSlab (cutWeight tau)
open TransportCap (power power_norm power_continuous)

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η)

/-- The derivative `(LG)_θ = L_θG_θ` of a symbol at a fixed angle along its own generator. -/
def ownDeriv (G : ℝ × Space → Sphere → ℝ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  diff (Time.Domain.closedInterval D.pos) (fun q => G q θ) p (D.phase.L p θ)

variable {D} {G G' : ℝ × Space → Sphere → ℝ}

/-- The derivative along the own generators of a smooth symbol is smooth. -/
theorem ownDeriv_smooth (hG : D.phase.JointFunction G) : D.phase.JointFunction (ownDeriv D G) :=
  Dispersive.Rays.joint_diff hG Dispersive.Rays.joint_L

theorem joint_mul (hG : D.phase.JointFunction G) (hG' : D.phase.JointFunction G') :
    D.phase.JointFunction fun p θ => G p θ * G' p θ :=
  fun χ hχ ψ hψ => (hG χ hχ ψ hψ).mul (hG' χ hχ ψ hψ)

/-- A smooth function of the normal coordinates is a smooth symbol. -/
theorem joint_spatial {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    D.phase.JointFunction fun p _ => f p.2 := fun χ hχ ψ hψ => by
  have h : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  refine hf.comp_contDiffOn (h.comp (contDiff_snd.comp contDiff_fst).contDiffOn fun q hq => ?_)
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := D.phase.of_chart hq
  exact χ.map_source hx

/-- The real powers of the null lapse are smooth symbols. -/
theorem joint_power (a : ℝ) : D.phase.JointFunction fun p θ => D.b p θ ^ a :=
  fun χ hχ ψ hψ => by
    refine ContDiffOn.rpow_const_of_ne (PhaseSlab.joint_b (P := D.phase) χ hχ ψ hψ)
      fun q hq => ?_
    obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := D.phase.of_chart hq
    have h1 : PositivePhase.functionIn χ ψ D.b (coords χ p,ψ θ) = D.b p θ := by
      rw [PositivePhase.functionIn,PositivePhase.base_coords hx,ψ.left_inv hθ.1]
    exact fun h => (D.phase.b_pos hp (mem_univ θ)).ne' (h1.symm.trans h)

/-- The cut weights `ιb^aτβ^n` are smooth symbols. -/
theorem joint_cut (a : ℝ) (n : ℕ) : D.phase.JointFunction (cutWeight D.toOpticalSlab q.ι a n) :=
  joint_mul (joint_mul (joint_mul (joint_spatial D.cut.ι_smooth) (joint_power a))
    (PhaseSlab.joint_tau D.phase)) fun χ hχ ψ hψ =>
      ((PhaseSlab.joint_b (P := D.phase) χ hχ ψ hψ).sub contDiffOn_const).pow n

/-- A smooth symbol times a tensor power of `w` is an amplitude. -/
theorem smooth_amplitude (hG : D.phase.JointFunction G) (k : ℕ) :
    D.Amplitude (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) where
  borel := by
    have h1 : Continuous fun z : ↥(region S) × Sphere => G z.1 z.2 :=
      PhaseSlab.joint_continuous hG
    have h2 : Measurable fun z : ↥(region S) × D.cap =>
        (D.components z.1 (D.w z.1 z.2),((G z.1 z.2 : ℝ) : ℂ)) :=
      ((w_measurable D).prodMk (Complex.measurable_ofReal.comp h1.measurable)).comp
        (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
    exact (power_continuous (W := ℂ) k).comp_stronglyMeasurable h2.stronglyMeasurable
  bounded p hp := by
    have hH := (FixedInput.H_pos q).le
    have h1 : Continuous (G p) := (PhaseSlab.joint_continuous hG).comp
      (continuous_const.prodMk continuous_id : Continuous fun θ : Sphere =>
        ((⟨p,hp⟩ : ↥(region S)),θ))
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
    refine ⟨(√(2^D.j) * (q.H * D.δ))^k * C,fun θ hθ => ?_⟩
    rw [tensor,power_norm,Complex.norm_real]
    have h2 : ‖D.components p (D.w p θ)‖ ≤ √(2^D.j) * (q.H * D.δ) :=
      (slope_lengths D hp θ).1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (D.mem_cap.mp hθ) hH) (Real.sqrt_nonneg _))
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 k) (hC θ (mem_univ θ)) (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans h2) k)

end Curvature.Optical.CapProducts
