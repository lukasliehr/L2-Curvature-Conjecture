import Curvature.Initial.PlanarMultipliers.Extension
import Curvature.Fourier.Normalization.Gradient
import Curvature.Sharp.Sobolev.FirstOrder
import Curvature.Sobolev.ThreeSmooth

/-!
# Classical compact products in the first planar Sobolev space

Weak coordinate differentiation gives both membership and the
exact norm for a compact C¹ product. The fourth-norm estimate
uses the fixed order-1/2 embedding once.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.PlanarMultipliers
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Sobolev (HasWeakGradient classicalGradient_memLp)
open Sharp.PlaneSobolev (C C_pos half_range four)

variable {f : Field}

theorem four_pos : 0 < C (1/2) := C_pos half_range

theorem fourth {b : ℝ} (hb : 1/2 ≤ b) {u : Horizontal b} (hu : Represents f u) :
    MemLp f 4 volume ∧ lpNorm f 4 volume ≤ C (1/2) * ‖u‖ := by
  have he := physical half_range.1.le (hu.lower hb)
  have ht := four (Hs.lower hb u)
  rw [eLpNorm_congr_ae he] at ht
  have hv := (Lp.memLp (Hs.physical half_range.1.le (Hs.lower hb u))).1.congr he
  refine ⟨⟨hv,ht.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)⟩,?_⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) ht
  rw [toReal_eLpNorm hv,ENNReal.toReal_mul,ENNReal.toReal_ofReal four_pos.le,toReal_enorm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Hs.norm_lower_le hb u) four_pos.le)

theorem weak_gradient (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    HasWeakGradient ⊤ ((hf.continuous.memLp_of_hasCompactSupport hk (p := 2) (μ := volume)).toLp f)
      ((classicalGradient_memLp hf hk 2).toLp _) := by
  let h := hf.continuous.memLp_of_hasCompactSupport hk (p := 2) (μ := volume)
  let k := classicalGradient_memLp hf hk 2
  refine ⟨((Lp.memLp (h.toLp f)).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun j => ?_⟩
  refine (Sobolev.hasWeakDeriv_of_contDiffOn (Ω := ⊤) (μ := volume) hf.contDiffOn
    (axis j)).congr (ae_restrict_of_ae h.coeFn_toLp.symm) (ae_restrict_of_ae ?_)
  filter_upwards [k.coeFn_toLp] with x hx
  exact congrArg (fun z : Gradient 2 ℂ => z j) hx.symm

theorem energy (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    ∃ u : Horizontal 1, Represents f u ∧
      ‖u‖^2 = lpNorm f 2 volume ^ 2 + lpNorm (classicalGradient f) 2 volume ^ 2 := by
  let h := hf.continuous.memLp_of_hasCompactSupport hk (p := 2) (μ := volume)
  let k := classicalGradient_memLp hf hk 2
  have he := weak_gradient hf hk
  obtain ⟨g,hg,_⟩ := Sobolev.weak_gradient_components he
  obtain ⟨u,hu⟩ := (Fourier.Normalization.radial_iff_one (h.toLp f)).mp
    ((Fourier.Normalization.radial_iff_partials _).mpr fun j => ⟨g j,hg j⟩)
  refine ⟨u,represents zero_le_one (by rw [hu]; exact h.coeFn_toLp),?_⟩
  have hw : HasWeakGradient ⊤ (Hs.physical zero_le_one u) (k.toLp _) := by rw [hu]; exact he
  rw [Hs.norm_one_sq hw,hu,Lp.norm_toLp,Lp.norm_toLp,toReal_eLpNorm h.1,toReal_eLpNorm k.1]

theorem test_energy (φ : Core) :
    ‖testMap 1 φ‖^2 = lpNorm (⇑φ) 2 volume^2 +
      lpNorm (classicalGradient (⇑φ)) 2 volume ^ 2 := by
  obtain ⟨u,hu,he⟩ := energy (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  rw [(core_rep 1 φ).unique hu,he]

theorem product_gradient {m : Field} (hm : ContDiff ℝ 1 m) (hf : ContDiff ℝ 1 f) :
    classicalGradient (m * f) = m • classicalGradient f + f • classicalGradient m := by
  funext x
  apply PiLp.ext
  intro i
  change fderiv ℝ (m * f) x (axis i) = _
  rw [fderiv_mul (hm.differentiable one_ne_zero x) (hf.differentiable one_ne_zero x),
    add_apply,smul_apply,smul_apply]
  rfl

end Curvature.Initial.PlanarMultipliers
