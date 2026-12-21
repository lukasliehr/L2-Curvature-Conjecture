import Curvature.Harmonic.Exterior.Decay.Weighted
import Curvature.Analysis.RadialCutoff

/-!
# Extension from the exterior and pointwise decay

For Step 2 of `st:a3-harmonic-order:coordinates`, the cutoff field
vanishes on a collar, so all derivatives of its zero extension are
zero extensions. The norm on the whole space has no boundary terms.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Weighted.ExteriorBound
open Sobolev Mixed


def cutoff (s R : ℝ) (x : X) := 1 - RadialCutoff.η 0 ((s+R)/2) R x

variable {s R : ℝ}

theorem cutoff_spec (hs : 0 < s) (hR : s < R) :
    ExteriorCutoff ((s+R)/2) R (cutoff s R) := by
  let a := (s+R)/2
  have ha : 0 < a := by unfold a; linarith
  have har : a < R := by unfold a; linarith
  obtain ⟨hc,_,_,hb,_,_⟩ := radial_cutoff (Or.inr rfl) (0:X) ha har
  refine ⟨contDiff_const.sub hc,fun x => ⟨sub_nonneg.mpr (hb x).2,
    sub_le_self _ (hb x).1⟩,fun x hx => ?_,fun x hx => ?_⟩
  · have h : Extension.Ball.Density.Radial.radius (0:X) x ≤ a + (R-a)/4 := by
      change ‖x - 0‖ ≤ _
      rw [sub_zero]
      exact hx.trans (le_add_of_nonneg_right (by positivity))
    exact sub_eq_zero.mpr (RadialCutoff.inner_one har h).symm
  · have h : a + 3*(R-a)/4 ≤ Extension.Ball.Density.Radial.radius (0:X) x := by
      change _ ≤ ‖x - 0‖
      rw [sub_zero]
      linarith
    exact (congrArg (fun z : ℝ => 1-z) (RadialCutoff.outer_zero har h)).trans (sub_zero _)

section Extension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E}

theorem zero_extension {a : ℝ} {k : ℕ} (hf : LocalSobolev (exterior s) k f)
    (hs : 0 < s) (ha : s < a) (hz : f =ᵐ[vol (collar s a)] 0) (δ : ℝ) :
    weightedNorm ⊤ k δ ((exterior s : Set X).indicator f) =
      weightedNorm (exterior s) k δ f := by
  unfold weightedNorm normSq
  apply congrArg (fun y : ℝ≥0∞ => y ^ (1 / 2 : ℝ))
  refine Finset.sum_congr rfl fun α _ => congrArg (· ^ 2) ?_
  have h₀ := hf.vanish (V := collar s a) inf_le_left hz (mem_indices.mp α.property)
  have he := weak_extend_zero hs ha hf.localL2 (hf.derivative_local α) (hf.weak α) hz h₀
  have hh := derivative_unique (show HasWeakPartial ⊤ α.val ((exterior s : Set X).indicator f)
    ((exterior s : Set X).indicator (derivative (exterior s) α.val f)) from he)
  rw [vol_top] at hh
  rw [vol_top,vol,← eLpNorm_indicator_eq_eLpNorm_restrict (exterior s).isOpen.measurableSet]
  apply eLpNorm_congr_ae
  filter_upwards [hh] with x hx
  rw [weightedPartial,hx]
  by_cases h : x ∈ (exterior s : Set X)
  · rw [indicator_of_mem h,indicator_of_mem h,weightedPartial]
  · rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]

theorem cutoff_extension (hs : 0 < s) (hR : s < R) (hf : MemWeighted (exterior s) 2 (-1/2) f) :
    MemWeighted ⊤ 2 (-1/2) (fun x => cutoff s R x • f x) ∧
    weightedNorm ⊤ 2 (-1/2) (fun x => cutoff s R x • f x) ≤
      cost (cutoff s R) (-1/2) 2 * weightedNorm (exterior s) 2 (-1/2) f := by
  have he := cutoff_spec hs hR
  let a := (s + R)/2
  have ha : s < a := by unfold a; linarith
  let g := fun x => cutoff s R x • f x
  have hg := hf.1.mul_smooth he.1.contDiffOn
  have hz : g =ᵐ[vol (collar s a)] 0 := by
    filter_upwards [ae_restrict_mem (collar s a).isOpen.measurableSet] with x hx
    exact (congrArg (· • f x) (he.2.2.1 x (le_of_lt hx.2))).trans (zero_smul _ _)
  have h₀ : (exterior s : Set X).indicator g = g := by
    funext x
    by_cases h : x ∈ (exterior s : Set X)
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h]
    unfold g
    rw [he.2.2.1 x ((not_lt.mp h).trans ha.le),zero_smul]
  have h₁ := hg.extend_zero hs ha hz
  have h₂ := (zero_extension hg hs ha hz (-1/2)).trans_le (weighted_bound hf he)
  change LocalSobolev ⊤ 2 ((exterior s : Set X).indicator g) at h₁
  rw [h₀] at h₁
  change weightedNorm ⊤ 2 (-1/2) ((exterior s : Set X).indicator g) ≤ _ at h₂
  rw [h₀] at h₂
  exact ⟨⟨h₁,h₂.trans_lt (ENNReal.mul_lt_top (finite_cost he _ _) hf.2)⟩,h₂⟩

omit [CompleteSpace E] in
theorem continuous_cutoff (hs : 0 < s) (hR : s < R) (hf : ContinuousOn f (exterior s)) :
    Continuous (fun x => cutoff s R x • f x) := by
  have he := cutoff_spec hs hR
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : s < ‖x‖
  · exact he.1.continuous.continuousAt.smul (hf.continuousAt ((exterior s).isOpen.mem_nhds h))
  have hx : ‖x‖ < (s+R)/2 := by linarith
  apply (continuousAt_const (y := (0 : E))).congr
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [he.2.2.1 y hy.le,zero_smul]

end Extension

def pointCost (s R : ℝ) : ℝ := (pointConstant (-1/2) * cost (cutoff s R) (-1/2) 2).toReal

theorem pointCost_nonneg (s R : ℝ) : 0 ≤ pointCost s R := ENNReal.toReal_nonneg

variable {E : Type*} [NormedAddCommGroup E] {f : X → E}

theorem decay [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hs : 0 < s) (hR : s < R)
    (hf : MemWeighted (exterior s) 2 (-1/2) f) (hc : ContinuousOn f (exterior s))
    {M : ℝ} (hb : weightedNorm (exterior s) 2 (-1/2) f ≤ ENNReal.ofReal M) (hm : 0 ≤ M)
    {x : X} (hx : R < ‖x‖) :
    Real.sqrt (weight x) * ‖f x‖ ≤ pointCost s R * M := by
  obtain ⟨hg,hk⟩ := cutoff_extension hs hR hf
  have h := (hg.pointwise_bound (continuous_cutoff hs hR hc) x).trans
    (mul_le_mul_right (hk.trans (mul_le_mul_right hb _)) _)
  rw [← mul_assoc] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (pointConstant_lt_top _).ne (finite_cost (cutoff_spec hs hR) _ _).ne)
    ENNReal.ofReal_ne_top) h
  rw [toReal_enorm,powWeight_norm,(cutoff_spec hs hR).2.2.2 x hx,one_smul,
    show -(-1/2:ℝ) = 1/2 by norm_num,← Real.sqrt_eq_rpow,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hm] at ht
  exact ht

end Curvature.Weighted.ExteriorBound
