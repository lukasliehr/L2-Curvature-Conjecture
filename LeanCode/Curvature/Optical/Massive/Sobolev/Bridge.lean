import Curvature.Optical.Massive.Sobolev.Estimate
import Curvature.Optical.Massive.Lists.Fixed

/-!
# Interpolation for fixed subspaces of direct sums

Package the two applications of the interpolation theorem at the
actual subspace types, including the two endpoint identifications.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Sums

open Sobolev (L2Class Hs)
open Sharp.Euclidean (realSize)
variable {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : PiLp 2 H →L[ℝ] PiLp 2 H} {P : Submodule ℝ Y}
    (i : fixed Q →L[ℝ] P) (hi : Function.Injective i) {B s : ℝ}

def fixedLevel (s : ℝ) (x : P) := level i hi s x

theorem fixed_zero (x : P) : fixedLevel i hi 0 x = ‖x‖ₑ := by simp [fixedLevel,level]

theorem fixed_one (u : fixed Q) : fixedLevel i hi 1 (i u) = ‖u‖ₑ := by
  simp only [fixedLevel,level,one_ne_zero,↓reduceIte,first_image i hi]

theorem fixed_interior (hs : s ∈ Ioo (0:ℝ) 1) (x : P) :
    fixedLevel i hi s x = (Curvature.Interpolation.inclusion i.toLinearMap hi).size s x := by
  simp only [fixedLevel,level,if_neg hs.1.ne',if_neg hs.2.ne]

theorem fixed_forward (U : P →L[ℝ] L2Class 2 E) (hB : 0 < B)
    (h₀ : ∀ x, ‖U x‖ ≤ B * ‖x‖)
    (h₁ : ∀ v, ∃ w, Hs.realPhysical zero_le_one w = U (i v) ∧ ‖w‖ ≤ B * ‖v‖)
    (hs : s ∈ Icc (0:ℝ) 1) (x : P) :
    realSize s (U x) ≤ ENNReal.ofReal (B * max (factor s) (factor s)⁻¹) * fixedLevel i hi s x :=
  forward_estimate i hi U hB h₀ h₁ hs x

theorem fixed_back (U : L2Class 2 E →L[ℝ] P) (hB : 0 < B)
    (h₀ : ∀ x, ‖U x‖ ≤ B * ‖x‖)
    (h₁ : ∀ v, ∃ w, i w = U (Hs.realPhysical zero_le_one v) ∧ ‖w‖ ≤ B * ‖v‖)
    (hs : s ∈ Icc (0:ℝ) 1) (x : L2Class 2 E) :
    fixedLevel i hi s (U x) ≤ ENNReal.ofReal (B * max (factor s) (factor s)⁻¹) * realSize s x :=
  back_estimate i hi U hB h₀ h₁ hs x

end Curvature.Optical.Massive.Sums
