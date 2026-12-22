import Curvature.Initial.ShellLapse.Pointwise

/-!
# Exterior lapse bounds in auxiliary volume

Use the full cap array as a common majorant for the spatial gradient
and its ordinary derivative. The first derivative is uniformly small
and can therefore multiply the square-integrable connection symbols.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open CapArea (frame)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open Cap.Outer (F actual)
open Sobolev (classicalGradient axis)
open Continuity (dV)
open ForcedStrip (Low)
open ShellPointwise (gradLength)
open SelectedCartesian (core outer core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {D : CutoffInput p}
    {Cm C : ℝ} {u : Inversion.Seed}
local notation "ε" => D.d.η.toReal
variable (r : Bounds.Regular D.g u) (w : Sphere)
    (ho : ShellOuter.Control r D.k C D.d.η.toReal) (hm : AuxiliaryMetric.Result D Cm)
local notation "a" => r.a w
local notation "T" => Low.symbols D.g
local notation "Z" => F (frame w) (actual D.g D.k u)

def cost (Cm C : ℝ) :=
  max 1 (max (2 * (6 * C)) (2 * (324 * (C + 3 * C * Cm))))

theorem cost_one (Cm C : ℝ) : 1 ≤ cost Cm C := le_max_left ..

include ho hm

theorem gradient {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) :
    eLpNorm (gradLength r a) q ((dV D.g).restrict coreᶜ) ≤
      ENNReal.ofReal (cost Cm C * ε) := by
  have he : eLpNorm Z 2 outer ≤ ENNReal.ofReal (C * ε) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono ShellOuter.outer_subset le_rfl)).trans
      (ho.volume_le (frame w))
  have hz : eLpNorm Z q outer ≤ ENNReal.ofReal (C * ε) := by
    rcases hq with rfl|rfl
    · exact he
    exact SelectedNormal.fourth he fun _ hx => ho.F_le _ (ShellOuter.outer_subset hx)
  refine (SelectedNormal.geometric (A := 6*C) hm hq ?_).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) ENNReal.toReal_nonneg))
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ q).trans (mul_le_mul_right hz _)
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ gradLength r a x from Real.sqrt_nonneg _)]
  exact ShellPointwise.grad_le ho w x (hm.elliptic.2 x)

theorem majorant_two :
    eLpNorm (majorant D u w C) 2 outer ≤ ENNReal.ofReal ((C + 3*C*Cm)*ε) := by
  have hn := ho.nonneg
  have hb := zero_le_one.trans hm.one
  have he : 0 ≤ ε := ENNReal.toReal_nonneg
  have hm' := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hn
  have hf := (Cap.Outer.smooth_F ho.smooth (frame w)).continuous.norm
  have ht := (AuxiliaryMetric.symbols_smooth D).continuous.norm
  have hs := eLpNorm_add_le (μ := outer) hf.aestronglyMeasurable
    (ht.aestronglyMeasurable.const_smul (3 * (C * ε))) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_const_smul,eLpNorm_norm,eLpNorm_norm,Real.enorm_of_nonneg hm'] at hs
  have hz : eLpNorm Z 2 outer ≤ ENNReal.ofReal (C * ε) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono ShellOuter.outer_subset le_rfl)).trans
      (ho.volume_le (frame w))
  have hΓ := (eLpNorm_mono_measure _ SelectedNormal.outer_le).trans (SelectedCartesian.symbol_pair hm).1
  refine hs.trans ((add_le_add hz (mul_le_mul_right hΓ _)).trans ?_)
  rw [← ENNReal.ofReal_mul hm',← ENNReal.ofReal_add hn (mul_nonneg hm' (mul_nonneg hb he))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hb (Annulus.Auxiliary.size_one D)) hm').trans_eq (by ring))

theorem mixed :
    eLpNorm (SelectedLog.mixed r w a) 2 ((dV D.g).restrict coreᶜ) ≤
      ENNReal.ofReal (cost Cm C * ε) := by
  refine (SelectedNormal.geometric (A := 324 * (C + 3*C*Cm)) hm (Or.inl rfl) ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) ENNReal.toReal_nonneg))
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 324)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2).trans
    (mul_le_mul_right (majorant_two r w ho hm) _)
  filter_upwards [ae_restrict_mem (μ := volume) core_open.measurableSet.compl] with x hx
  have hn := ho.nonneg
  rw [Real.norm_of_nonneg (show 0 ≤ SelectedLog.mixed r w a x from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ majorant D u w C x by unfold majorant; positivity)]
  exact mixed_le r w ho hx

end Curvature.Initial.ShellLapse
