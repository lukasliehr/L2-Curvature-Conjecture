import Curvature.Optical.Massive.Slice.Morrey.Weak
import Curvature.Sobolev.Morrey
import Curvature.Optical.Massive.Leaf

/-!
# Three-term bounds and Morrey on the whole plane

For `st:a16-massive:slice`, keep the physical norms in real form
after proving their finiteness. The Morrey estimate is used with the
actual weak gradient, and the quartic estimate at half order also
applies at order one by inclusion.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Slice.Morrey

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis HasWeakGradient)
open Sharp.PlaneSobolev (C C_pos half_range)

variable {W : Type*} [NormedAddCommGroup W]

private theorem weighted {p : ℝ≥0∞} {u : X → W} (hu : MemLp u p volume)
    {A : ℝ} (ha : 0 ≤ A) :
    lpNorm (fun x => A * ‖u x‖) p volume = A * lpNorm u p volume := by
  change lpNorm (A • (fun x => ‖u x‖)) p volume = _
  rw [lpNorm_const_smul,lpNorm_norm hu.1,coe_nnnorm,Real.norm_of_nonneg ha]

theorem three {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {u : X → W} {v : X → E} {w : X → F} {z : X → G} {a b d : ℝ}
    (hu : AEStronglyMeasurable u volume) (hv : MemLp v 4 volume)
    (hw : MemLp w 4 volume) (hz : MemLp z 4 volume) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : ∀ᵐ x ∂volume, ‖u x‖ ≤ a*‖v x‖ + b*‖w x‖ + d*‖z x‖) :
    MemLp u 4 volume ∧ lpNorm u 4 volume ≤ a*lpNorm v 4 volume + b*lpNorm w 4 volume +
      d*lpNorm z 4 volume := by
  have hm : MemLp (fun x => a*‖v x‖) 4 volume := hv.norm.const_mul a
  have hn : MemLp (fun x => b*‖w x‖) 4 volume := hw.norm.const_mul b
  have hr : MemLp (fun x => d*‖z x‖) 4 volume := hz.norm.const_mul d
  have hs := (hm.add hn).add hr
  refine ⟨hs.mono' hu he,?_⟩
  have hl := ENNReal.toReal_mono hs.2.ne (eLpNorm_mono_ae_real he)
  rw [toReal_eLpNorm hu,toReal_eLpNorm hs.1] at hl
  rw [← weighted hv ha,← weighted hw hb,← weighted hz hd]
  exact hl.trans ((lpNorm_add_le (hm.add hn) (by norm_num)).trans
    (add_le_add (lpNorm_add_le hm (by norm_num)) le_rfl))

def morreyCost :=
  max (Sobolev.Morrey.unitVolume 2 ^ (-1 / 4 : ℝ)) (Sobolev.Morrey.constant 2 4)

theorem morreyCost_nonneg : 0 ≤ morreyCost :=
  le_max_of_le_right (Sobolev.Morrey.constant_nonneg (by norm_num))

theorem sup [NormedSpace ℝ W] [CompleteSpace W] {u : X → W} {g : X → Gradient 2 W}
    (hu : MemLp u 4 volume) (hg : MemLp g 4 volume) (hw : HasWeakGradient ⊤ u g) :
    MemLp u ⊤ volume ∧ lpNorm u ⊤ volume ≤
      morreyCost * (lpNorm u 4 volume + lpNorm g 4 volume) := by
  have hp : ((2 : ℕ) : ℝ) < 4 := by norm_num
  have hu' : MemLp u (ENNReal.ofReal 4) volume := by simpa using hu
  have hg' : MemLp g (ENNReal.ofReal 4) volume := by simpa using hg
  obtain ⟨v,_,he,hv,_⟩ := Sobolev.Morrey.whole hp hu' hg' hw
  have hb : eLpNorm u ⊤ volume ≤ ENNReal.ofReal morreyCost *
      (eLpNorm u 4 volume + eLpNorm g 4 volume) := by
    have hh := (hv.combined hp le_rfl).2
    rw [ENNReal.ofReal_ofNat] at hh
    rw [← eLpNorm_congr_ae he,eLpNorm_exponent_top]
    exact (eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun x =>
      le_iSup₂_of_le x (Set.mem_univ _) le_rfl)).trans hh
  have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := morreyCost))
    (ENNReal.add_lt_top.mpr ⟨hu.2,hg.2⟩)
  refine ⟨⟨hu.1,hb.trans_lt ht⟩,?_⟩
  have h := ENNReal.toReal_mono ht.ne hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal morreyCost_nonneg,
    ENNReal.toReal_add hu.2.ne hg.2.ne,toReal_eLpNorm hu.1,toReal_eLpNorm hu.1,
    toReal_eLpNorm hg.1] at h

theorem quartic [InnerProductSpace ℂ W] [CompleteSpace W] {b : ℝ}
    (hb : 1/2 ≤ b) (u : Hs b 2 W) :
    MemLp (value (half_range.1.le.trans hb) u) 4 volume ∧
    lpNorm (value (half_range.1.le.trans hb) u) 4 volume ≤ C (1/2) * ‖u‖ := by
  have he := Graph.Perturbation.four hb u
  rw [← ofReal_norm u,← ENNReal.ofReal_mul (C_pos half_range).le] at he
  refine ⟨⟨Lp.aestronglyMeasurable _,he.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  rw [← toReal_eLpNorm (Lp.aestronglyMeasurable _)]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (C_pos half_range).le (norm_nonneg _)) he

end Curvature.Optical.Massive.Slice.Morrey
