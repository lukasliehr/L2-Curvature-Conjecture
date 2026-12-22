import Curvature.Exterior.Interior.Basic
import Curvature.Extension.Classical.Notation
import Curvature.Sobolev.Morrey

/-!
# A uniform ball estimate for continuous representatives

For `st:fd094-1:schauder-step`, apply Morrey to the scalar field and
to its full gradient with the same extension constant. Uniqueness of
the continuous representative identifies the actual values everywhere
on the open ball, with no regularity requirement at its boundary.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Interior

open Extension.Ball.Density (D₁ Cutoff)
open Extension.Classical (holderSeminorm)
open Sobolev (HasWeakGradient hasWeakDeriv_of_contDiffOn axis)

private def factor (p : ℝ) :=
  max 1 (max (Sobolev.Morrey.holderConstant 3 p)
    (max (Sobolev.Morrey.unitVolume 3 ^ (-1 / p)) (Sobolev.Morrey.constant 3 p)))

def morreyFieldCost (r p : ℝ) :=
  factor p * (Cutoff.standard 3).M₁ r (ENNReal.ofReal p)

variable {r p : ℝ}

theorem morreyFieldCost_pos (hr : 0 < r) (p : ℝ) : 0 < morreyFieldCost r p :=
  mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    ((Cutoff.standard 3).bound_pos hr 1 (ENNReal.ofReal p))

theorem morrey_field {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : Space → E} {W : ℝ≥0∞}
    (hr : 0 < r) (hp : (3:ℝ) < p) (hv : ContDiffOn ℝ ∞ v (O r))
    (h₀ : MemLp v (ENNReal.ofReal p) (μ r)) (h₁ : MemLp (D₁ v) (ENNReal.ofReal p) (μ r))
    (hb : eLpNorm v (ENNReal.ofReal p) (μ r) + eLpNorm (D₁ v) (ENNReal.ofReal p) (μ r) ≤ W) :
    (∀ x ∈ O r, ‖v x‖ₑ ≤ ENNReal.ofReal (morreyFieldCost r p) * W) ∧
      holderSeminorm (O r) (1 - 3/p) v ≤ ENNReal.ofReal (morreyFieldCost r p) * W := by
  have hw : HasWeakGradient (Sobolev.BallApprox.domain 0 r) v (D₁ v) :=
    ⟨hv.continuousOn.locallyIntegrableOn measurableSet_ball,
      fun i => hasWeakDeriv_of_contDiffOn (hv.of_le (by simp)) (axis i)⟩
  have hp' : ((3:ℕ) : ℝ) < p := by simpa using hp
  obtain ⟨_,u,_,_,_,_,_,hm,he,hu⟩ := Sobolev.Morrey.on_ball hp' hr h₀ h₁ hw
  have heq : EqOn v u (O r) := hu v hv.continuousOn EventuallyEq.rfl
  have h := hm.combined hp' (he.trans (mul_le_mul_right hb _))
  have hc : 0 ≤ factor p := zero_le_one.trans (le_max_left _ _)
  rw [morreyFieldCost,ENNReal.ofReal_mul hc,mul_assoc]
  constructor
  · intro x hx
    rw [heq hx]
    refine le_trans (le_iSup₂_of_le x hx le_rfl) (h.2.trans ?_)
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      ((le_max_right _ _).trans (le_max_right _ _))) _
  · have hexp : 1 - 3/p = Sobolev.Morrey.exponent 3 p := by
      simp [Sobolev.Morrey.exponent]
    rw [hexp]
    refine le_trans ?_ (h.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      ((le_max_left _ _).trans (le_max_right _ _))) _))
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_
    rw [heq hx,heq hy,ENNReal.ofReal_div_of_pos
      (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _),ofReal_norm]
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy le_rfl))

end Curvature.Exterior.Interior
