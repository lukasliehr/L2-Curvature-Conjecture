import Curvature.Weighted.Elliptic.UniformCentral.Geometry
import Curvature.Weighted.Elliptic.Data
import Curvature.Weighted.Elliptic.FilledInverse
import Curvature.Weighted.Elliptic.Critical.Compact.Recovery

/-!
# Choosing both constants before the coefficient fields

For Lemma 16.38 (`st:fd016-2:central`), use the explicit comparison
radius with N = 7. The recovery coefficient at this radius uses
the chart gradient and potential bounds on the whole thickening.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.JacobiData
open AtlasData (filledCost filledCost_real)
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    (D : JacobiData M) {P : ℝ}

def outerRadius (P : ℝ) :=
  max D.core.R₀ (4 * 7^2 * (filledCost D.Λ).toReal^2 * (D.B+P)^2)

theorem outerRadius_ge (P : ℝ) : D.core.R₀ ≤ D.outerRadius P := le_max_left _ _

theorem outerRadius_small (_hP : 1 ≤ P) :
    7 * ((filledCost D.Λ).toReal * (D.outerRadius P)^(-1/2:ℝ) * (D.B+P)) ≤ 1/2 := by
  let R := D.outerRadius P
  let A := (filledCost D.Λ).toReal
  have hr : 0 < R := D.core.radius_pos.trans_le (D.outerRadius_ge P)
  have he : 2*7*A*(D.B+P) ≤ √R := Real.le_sqrt_of_sq_le (by
    rw [show (2*7*A*(D.B+P))^2 = 4*7^2*A^2*(D.B+P)^2 by ring]
    exact le_max_right _ _)
  rw [neg_div,Real.rpow_neg hr.le,← Real.sqrt_eq_rpow]
  change 7 * (A * (√R)⁻¹ * (D.B+P)) ≤ 1/2
  rw [show 7 * (A * (√R)⁻¹ * (D.B+P)) = 7*A*(D.B+P) / √R by ring,
    div_le_iff₀ (Real.sqrt_pos.mpr hr)]
  linarith

def recoveryCost (P : ℝ) :=
  (D.core.uniform_recovery (D.outerRadius_ge P) D.one D.first_nonneg
    (by positivity : 0 ≤ D.Λ^2 * D.K₀^2)).choose

theorem recovery_spec (P : ℝ) :
    D.core.UniformRecovery (D.outerRadius P) D.Λ D.L₁ (D.Λ^2 * D.K₀^2) (D.recoveryCost P) :=
  (D.core.uniform_recovery (D.outerRadius_ge P) D.one D.first_nonneg
    (by positivity : 0 ≤ D.Λ^2 * D.K₀^2)).choose_spec

variable [MeasurableSpace M] [BorelSpace M]
    {g k : BilinearField I M} {hg : IsRiemannian I g}
    {D} (h : D.Member hg k) {Z : M → ℝ}

namespace Member

theorem small_error (hP : 1 ≤ P)
    (hb : eLpNorm (fun p => D.core.w p * Z p) 2 h.atlas.μ ≤ ENNReal.ofReal P) :
    7 * h.atlas.error Z (D.outerRadius P) ≤ 1/2 := by
  have hr := D.core.radius_pos.trans_le (D.outerRadius_ge P)
  have hp := zero_lt_one.trans_le hP
  have hc := (filledCost_real D.Λ).1
  have hd := D.size_nonneg
  have he := ENNReal.ofReal_le_ofReal (D.outerRadius_small hP)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    (filledCost_real D.Λ).2, ENNReal.ofReal_add hd hp.le,
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at he
  exact (mul_le_mul_right (mul_le_mul_right (add_le_add h.Qg_bound hb) _) _).trans he

theorem controls (P : ℝ) (hz : h.atlas.Potential Z)
    (hu : ∀ p, Z p ≤ D.Λ^2 * D.K₀^2) :
    h.atlas.RecoveryBound Z (D.outerRadius P) (D.recoveryCost P) := by
  refine h.atlas.recovery_of_uniform hz (D.outerRadius_ge P) (D.recovery_spec P) ?_ ?_
  · intro i x hx
    have hh := h.first i x (D.core.compactPlus_target (D.outerRadius_ge P) i hx)
    change h.atlas.Dg i x ≤ D.L₁ at hh
    rw [h.atlas.Dg_eq] at hh
    exact hh
  · intro i x _
    rw [abs_of_nonneg (hz.nonneg _)]
    exact hu _

theorem make_potential (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ Z) (hz : ∀ p, 0 ≤ Z p)
    (hb : eLpNorm (fun p => D.core.w p * Z p) 2 h.atlas.μ ≤ ENNReal.ofReal P) :
    h.atlas.Potential Z :=
  ⟨hs,hz,⟨(D.core.w_smooth.continuous.mul hs.continuous).aestronglyMeasurable,
    hb.trans_lt ENNReal.ofReal_lt_top⟩⟩

end Member
end Curvature.Weighted.Elliptic.JacobiData
