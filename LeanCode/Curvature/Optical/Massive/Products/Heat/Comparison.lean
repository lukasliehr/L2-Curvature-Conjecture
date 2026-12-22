import Curvature.Optical.Massive.Data.Blocks

/-!
# Comparing area heat masses and Fourier blocks

Part (2) of `st:a16-massive:products`. Apply the four scalar block
comparisons to the actual families, with one common time operation.
The sharp density ratio costs at most √2 in converting the area
mass into the unweighted bulk heat list.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X Cutoff)
open Sharp.Frame (Leaf ListSpace)
open Sharp.HeatComparison (Preserves cost one_le_cost)
open Heat (Profiles)
open Heat.Parameter (Time Lists completed)
open Hodge (intervalMeasure)

variable {s C₀ h η : ℝ} {r : ℕ} {q : Mode} {f : Time s × X → ListSpace r}
    {u : Time s → Lists r}

theorem T_preserves (q : Mode) : Preserves (I := Time s)
    (fun f => Measurable[completed s,_] f) (T q) := by
  intro a b m hb he
  refine T_row q hb ?_
  cases q with
  | two => exact Eventually.of_forall he
  | sup => exact he

theorem Z_scale (q : Mode) {a b : ℕ → Time s → ℝ≥0∞} (c : ℝ≥0∞)
    (hb : ∀ j, Measurable[completed s,_] (b j)) (he : ∀ j t, a j t ≤ c * b j t) :
    Z q a ≤ c * Z q b := by
  refine (Z_mono q he).trans ?_
  rw [Z,Z,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  cases q with
  | two => exact (extended_norm_scale
      (show NullMeasurable (b j) (intervalMeasure s) from hb j).aemeasurable c 2).le
  | sup => exact iSup_le fun t => mul_le_mul_right (le_iSup (b j) t) _

namespace Family

variable (F : Family C₀ h η s) (p : Profiles) (C : Cutoff)

def areaSum (q : Mode) (u : Time s → Lists r) :=
  Z q fun j t => ‖F.areaBlock p u j t‖ₑ

theorem area_compare (hu : Admissible q f u) :
    (ENNReal.ofReal (cost (4*C₀) r p))⁻¹ * F.areaSum p q u ≤ realX C q u ∧
    realX C q u ≤ ENNReal.ofReal (cost (4*C₀) r p) * F.areaSum p q u := by
  have he (t : Time s) : (F.leaf t).read r (F.pivot u t) = u t :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hm := Sharp.Bands.measurable_masses F.time F.joint C p (u := F.pivot u)
    (by simp only [he]; exact hu.stronglyMeasurable)
  have hc := Sharp.HeatComparison.compare p C (L := F.leaf)
    (fun t => (F.slice t).leaf_density) (F.pivot u) (T_preserves q) hm
  simpa only [realX,areaSum,areaBlock,Z,Sharp.Bands.a,Sharp.Bands.d,Sharp.Bands.fourier,he]
    using hc

theorem block_bounds (u : Time s → Lists r) (j : ℕ) (t : Time s) :
    ‖F.areaBlock p u j t‖ₑ ≤ ENNReal.ofReal (√2) * ‖F.block p u j t‖ₑ ∧
    ‖F.block p u j t‖ₑ ≤ ENNReal.ofReal (√2) * ‖F.areaBlock p u j t‖ₑ := by
  rw [Lp.enorm_def,Lp.enorm_def,eLpNorm_congr_ae (F.block_ae p u j t)]
  exact Sharp.Frame.leaf_two (F.slice t).plane (F.areaBlock p u j t)

theorem area_conversion (hu : Admissible q f u) :
    F.areaSum p q u ≤ ENNReal.ofReal (√2) * F.Yq p q u ∧
    F.Yq p q u ≤ ENNReal.ofReal (√2) * F.areaSum p q u := by
  cases q with
  | two =>
    refine ⟨Z_scale .two _ (fun j => (F.block_measurable p hu j).1.enorm)
      (fun j t => (F.block_bounds p u j t).1),?_⟩
    exact Z_scale .two _ (fun j => (F.block_measurable p hu j).2)
      (fun j t => (F.block_bounds p u j t).2)
  | sup =>
    have hh : 1 ≤ ENNReal.ofReal (√2) := ENNReal.one_le_ofReal.mpr (by norm_num)
    have he : F.areaSum p .sup u ≤ ENNReal.ofReal (√2) * F.areaSum p .sup u :=
      le_mul_of_one_le_left' hh
    exact ⟨he,he⟩

end Family
end Curvature.Optical.Massive
