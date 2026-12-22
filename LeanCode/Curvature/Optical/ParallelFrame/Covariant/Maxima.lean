import Curvature.Optical.ParallelFrame.Covariant.Rays
import Curvature.Optical.Hodge.Setting.Coordinates

/-!
# Maximal norms supplied by the ordinary broad-face estimates

For `st:fd096-1:frame-covariant` change the initial area measure to
Lebesgue measure before applying the ray estimates. The remaining
norms already use the prescribed coordinate product measure.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open Sharp.Frame (basis SlabField)

namespace ParallelFrame

def rayCost (Λ : ℝ) := (1 + RaySup.cost Λ) * (Λ + 1)

theorem rayCost_pos {Λ : ℝ} (h : 1 ≤ Λ) : 0 < rayCost Λ := by
  have := RaySup.cost_pos h
  unfold rayCost
  positivity

theorem cap_norm {Λ b : ℝ} (P : Heat.Plane.Comparable Λ)
    (f : X → ℝ) {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4)
    (hf : eLpNorm f p P.μ ≤ ENNReal.ofReal b) :
    eLpNorm f p volume ≤ ENNReal.ofReal (Λ*b) := by
  have h : Λ ^ (1 / p.toReal) ≤ Λ := by
    refine (Real.rpow_le_rpow_of_exponent_le P.one_le (y := 1/p.toReal) (z := 1) ?_).trans_eq
      (Real.rpow_one _)
    rcases hp with rfl | rfl <;> norm_num
  rw [ENNReal.ofReal_mul P.pos.le]
  exact (Sharp.Frame.leaf_norm P f p).2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h) hf)

theorem two_bound {Λ b s : ℝ} {f g : RaySup.Field}
    (d : RaySup.TimeControl s f g) (hs : s ≤ 1) (hΛ : 1 ≤ Λ) (hb : 0 ≤ b)
    (hi : eLpNorm (RaySup.initial f) 2 volume ≤ ENNReal.ofReal (Λ*b))
    (hg : eLpNorm g 2 (slab s) ≤ ENNReal.ofReal b) :
    xt s 2 ⊤ f ≤ ENNReal.ofReal (rayCost Λ*b) := by
  have hh : ENNReal.ofReal s ^ (1/2:ℝ) ≤ 1 :=
    ENNReal.rpow_le_one (by simpa using ENNReal.ofReal_le_ofReal hs) (by norm_num)
  refine d.two.trans ((add_le_add hi ((mul_le_of_le_one_left zero_le hh).trans hg)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) hb]
  apply ENNReal.ofReal_le_ofReal
  have hc := RaySup.cost_pos hΛ
  rw [rayCost,mul_assoc,add_mul,one_mul]
  exact (show Λ * b + b = (Λ+1)*b by ring).trans_le (le_add_of_nonneg_right (by positivity))

theorem four_bound {Λ b s : ℝ} {f g a : RaySup.Field}
    (d : RaySup.Control s Λ f g a) (hb : 0 ≤ b)
    (hi : eLpNorm (RaySup.initial f) 4 volume ≤ ENNReal.ofReal (Λ*b))
    (hg : eLpNorm g 2 (slab s) ≤ ENNReal.ofReal b)
    (ha : eLpNorm a 2 (slab s) ≤ ENNReal.ofReal b)
    (hf : eLpNorm f 2 (slab s) ≤ ENNReal.ofReal b) :
    xt s 4 ⊤ f ≤ ENNReal.ofReal (rayCost Λ*b) := by
  have hΛ := d.compare
  have hc := RaySup.cost_pos hΛ
  refine (d.bounded (by positivity : 0 ≤ Λ*b) hb hb hb hi hg ha hf).trans
    (ENNReal.ofReal_le_ofReal ((RaySup.estimate_le hΛ (by positivity)).trans ?_))
  rw [← sq,Real.sq_sqrt hb,rayCost,mul_assoc]
  simp only [add_mul,one_mul]
  linarith only [mul_nonneg (zero_le_one.trans hΛ) hb,hb]

end ParallelFrame

namespace BroadFace

open ParallelFrame (rayCost cap_norm two_bound four_bound)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {ξ : SlabField 0 1}

/-- The auxiliary angular label does not enter any optical field. -/
def geometry := Hodge.Geometry.ofBroad H.toChart ⟨Sobolev.axis 0,by simp⟩

theorem smooth_zeta : Sharp.Frame.Smooth s H.zeta := H.geometry.zeta_smooth
theorem smooth_kappaBar : Sharp.Frame.Smooth s H.kappaBar := H.geometry.kappaBar_smooth

theorem ordinary_max (hξ : Sharp.Frame.Smooth s ξ)
    (ho : H.ordinary ξ ≤ ENNReal.ofReal (K₀*η)) {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) :
    xt s p ⊤ (H.length ξ) ≤ ENNReal.ofReal (rayCost Λ * (K₀*η)) := by
  have hb := mul_nonneg (zero_le_one.trans H.one_le_K₀) H.size.1.le
  have he : H.E₁ ξ ≤ ENNReal.ofReal (K₀*η) := le_self_add.trans (le_self_add.trans ho)
  have ht : H.bulk (H.Dt ξ) ≤ ENNReal.ofReal (K₀*η) := le_self_add.trans (le_self_add.trans he)
  have ha : H.bulk (H.gradient ξ) ≤ ENNReal.ofReal (K₀*η) :=
    le_add_self.trans (le_self_add.trans he)
  have hf : H.bulk ξ ≤ ENNReal.ofReal (K₀*η) := le_add_self.trans he
  have hi : H.cap ξ p ≤ ENNReal.ofReal (K₀*η) := by
    rcases hp with rfl | rfl
    · exact le_add_self.trans (le_self_add.trans ho)
    exact le_add_self.trans ho
  have h₀ := cap_norm (H.P 0) (RaySup.initial (H.length ξ)) hp hi
  rcases hp with rfl | rfl
  · exact two_bound (H.ray_control hξ).toTimeControl H.time.2 H.one_le hb h₀ ht
  exact four_bound (H.ray_control hξ) hb h₀ ht ha hf

theorem zeta_max {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) :
    xt s p ⊤ (H.length H.zeta) ≤ ENNReal.ofReal (rayCost Λ * (K₀*η)) :=
  H.ordinary_max H.smooth_zeta (le_add_self.trans (le_self_add.trans H.ordinary_bound)) hp

theorem kappaBar_max {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) :
    xt s p ⊤ (H.length H.kappaBar) ≤ ENNReal.ofReal (rayCost Λ * (K₀*η)) :=
  H.ordinary_max H.smooth_kappaBar (le_add_self.trans H.ordinary_bound) hp

end BroadFace
end Curvature.Optical
