import Curvature.Initial.SelectedCartesian.Basic

/-!
# Fourier H¹ control from integrals on both sides of the core

Take the weak derivative of the complete smooth field by testing
locally. Restrict only the norms of the field and the derivative.
No compactness of the entire support is assumed.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open Sobolev (HasWeakGradient)
open Bounds.VerticalTrace (gradient_energy)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Ambient → E} {a b d e : ℝ≥0∞}

theorem first_energy (hf : ContDiff ℝ 1 f) (ha : MemLp f 2 volume)
    (hb : MemLp (classicalGradient f) 2 volume) :
    H1real f ^ 2 = eLpNorm f 2 volume ^ 2 + eLpNorm (classicalGradient f) 2 volume ^ 2 := by
  classical
  have hw : HasWeakGradient ⊤ (ha.toLp f) (hb.toLp _) := by
    refine ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun j => ?_⟩
    refine (Sobolev.hasWeakDeriv_of_contDiffOn (Ω := ⊤) (μ := volume) hf.contDiffOn
      (axis j)).congr (ae_restrict_of_ae ha.coeFn_toLp.symm) (ae_restrict_of_ae ?_)
    filter_upwards [hb.coeFn_toLp] with x hx
    exact congrArg (fun z : Gradient 3 E => z j) hx.symm
  rw [H1real,dif_pos ha,Bounds.HxReal,gradient_energy hw.embed,← ofReal_norm,
    ← ofReal_norm,Sobolev.norm_embedL2,Sobolev.norm_embedGradientL2,
    ofReal_norm,ofReal_norm,Lp.enorm_toLp ha,Lp.enorm_toLp hb]

theorem h1 (hf : ContDiff ℝ 1 f) (ha : eLpNorm f 2 volume ≤ a)
    (hb : eLpNorm (classicalGradient f) 2 volume ≤ b) : H1real f ≤ a + b := by
  rcases eq_or_ne a ⊤ with rfl|ha'
  · simp
  rcases eq_or_ne b ⊤ with rfl|hb'
  · simp
  have hm : MemLp f 2 volume := ⟨hf.continuous.aestronglyMeasurable,ha.trans_lt (lt_top_iff_ne_top.mpr ha')⟩
  have hn : MemLp (classicalGradient f) 2 volume :=
    ⟨(Sobolev.classicalGradient_continuous hf).aestronglyMeasurable,hb.trans_lt (lt_top_iff_ne_top.mpr hb')⟩
  apply Weighted.le_of_sq_eNorm
  rw [first_energy hf hm hn,add_sq]
  exact add_le_add ((ENNReal.pow_le_pow_left ha).trans le_self_add) (ENNReal.pow_le_pow_left hb)

theorem h1_lower (hf : ContDiff ℝ 1 f) (ha : MemLp f 2 volume)
    (hb : MemLp (classicalGradient f) 2 volume) :
    eLpNorm f 2 volume ≤ H1real f ∧ eLpNorm (classicalGradient f) 2 volume ≤ H1real f := by
  constructor <;> apply Weighted.le_of_sq_eNorm <;> rw [first_energy hf ha hb]
  · exact le_self_add
  · exact le_add_self

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem split {U : Set Ambient} (hu : MeasurableSet U) (hf : Continuous f)
    (ha : eLpNorm f 2 (volume.restrict U) ≤ a) (hb : eLpNorm f 2 (volume.restrict Uᶜ) ≤ b) :
    eLpNorm f 2 volume ≤ a + b := by
  have he : U.indicator f + Uᶜ.indicator f = f := by
    funext y
    by_cases hy : y ∈ U <;> simp [hy]
  have h := eLpNorm_add_le ((hf.aestronglyMeasurable (μ := volume)).indicator hu)
    (hf.aestronglyMeasurable.indicator hu.compl) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [he,eLpNorm_indicator_eq_eLpNorm_restrict hu,
    eLpNorm_indicator_eq_eLpNorm_restrict hu.compl] at h
  exact h.trans (add_le_add ha hb)

theorem h1_split {U : Set Ambient} (hu : MeasurableSet U) (hf : ContDiff ℝ 1 f)
    (ha : eLpNorm f 2 (volume.restrict U) ≤ a)
    (hb : eLpNorm (classicalGradient f) 2 (volume.restrict U) ≤ b)
    (hd : eLpNorm f 2 (volume.restrict Uᶜ) ≤ d)
    (he : eLpNorm (classicalGradient f) 2 (volume.restrict Uᶜ) ≤ e) :
    H1real f ≤ (a + d) + (b + e) :=
  h1 hf (split hu hf.continuous ha hd) (split hu (Sobolev.classicalGradient_continuous hf) hb he)

end Curvature.Initial.SelectedCartesian
