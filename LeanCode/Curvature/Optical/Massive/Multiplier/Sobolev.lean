import Curvature.Optical.Massive.Multiplier.Real
import Curvature.Sharp.Interpolation.Real

/-!
# Products in the actual half-order Sobolev spaces

For `st:ff110-1:multiplier` the Fourier size estimate on spatial
classes gives membership and the same bound on the unique Sobolev
class. The real restriction uses the fixed subspace of the isometric
complexification of the whole input list.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Multiplier

open Sharp (X Cutoff H hSize)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Hs Gradient HasWeakGradient Complexified embedL2)
open Sobolev.Complexified (embed)

theorem half_nonneg : (0:ℝ) ≤ 1/2 := by norm_num

theorem finite_size {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {m : X → 𝕜} {g : X → Gradient 2 𝕜} (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) :
    size m g < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨hm.2,hg.2⟩

variable (C : Cutoff) {E : Type*} [NormedAddCommGroup E]

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

theorem physical_half (u : H (1/2) E) :
    hSize (1/2) (𝓕 (Hs.physical half_nonneg u) : L2Class 2 E) = ‖u‖ₑ := by
  rw [Sharp.hSize_congr _ (Hs.fourier_physical half_nonneg u),Sharp.hSize_frequency]

theorem half_member {u : L2Class 2 E} {b : ℝ≥0∞}
    (h : hSize (1/2) (𝓕 u : L2Class 2 E) ≤ b) (hb : b < ⊤) :
    ∃ v : H (1/2) E, Hs.physical half_nonneg v = u ∧ ‖v‖ₑ ≤ b := by
  have he := (Sharp.finite_iff (s := 1/2)
    (Lp.aestronglyMeasurable (𝓕 u : L2Class 2 E))).mp (h.trans_lt hb)
  obtain ⟨v,hv,_⟩ := he
  have hv' : Hs.physical half_nonneg v = u :=
    (Lp.fourierTransformₗᵢ X E).injective (Lp.ext
      ((Hs.fourier_physical half_nonneg v).trans hv))
  exact ⟨v,hv',by rwa [← physical_half,hv']⟩

include C in
theorem complex_product {m : X → ℂ} {g : X → Gradient 2 ℂ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    (u : H (1/2) E) :
    ∃ v : H (1/2) E, ⇑(Hs.physical half_nonneg v) =ᵐ[volume]
        (fun x => m x • Hs.physical half_nonneg u x) ∧
      ‖v‖ₑ ≤ ENNReal.ofReal cost * size m g * ‖u‖ₑ := by
  have he := complexOp_ae hm (Hs.physical half_nonneg u)
  have hh := half_complex C hm hg hw he
  rw [physical_half] at hh
  obtain ⟨v,hv,hb⟩ := half_member hh (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finite_size hm hg)) enorm_lt_top)
  exact ⟨v,hv.symm ▸ he,hb⟩

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_member {u : L2Class 2 E} {b : ℝ≥0∞} (h : realSize (1/2) u ≤ b) (hb : b < ⊤) :
    ∃ v : Hs.realSpace (1/2) 2 E, Hs.realPhysical half_nonneg v = u ∧ ‖v‖ₑ ≤ b := by
  obtain ⟨w,hw,_⟩ := half_member (u := embedL2 u) h hb
  obtain ⟨v,hv⟩ := (Sharp.Interpolation.mem_real_iff half_nonneg u).mpr ⟨w,hw⟩
  exact ⟨v,hv,by rwa [← Sharp.Euclidean.realSize_physical half_nonneg v,hv]⟩

include C in
theorem real_product {m : X → ℝ} {g : X → Gradient 2 ℝ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    (u : Hs.realSpace (1/2) 2 E) :
    ∃ v : Hs.realSpace (1/2) 2 E, ⇑(Hs.realPhysical half_nonneg v) =ᵐ[volume]
        (fun x => m x • Hs.realPhysical half_nonneg u x) ∧
      ‖v‖ₑ ≤ ENNReal.ofReal cost * size m g * ‖u‖ₑ := by
  have he := Sharp.Frame.multiply_ae hm (Hs.realPhysical half_nonneg u)
  have hh := half_real C hm hg hw he
  rw [Sharp.Euclidean.realSize_physical] at hh
  obtain ⟨v,hv,hb⟩ := real_member hh (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finite_size hm hg)) enorm_lt_top)
  exact ⟨v,hv.symm ▸ he,hb⟩

include C in
theorem mixed_product {m : X → ℂ} {g : X → Gradient 2 ℂ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    (u : Hs.realSpace (1/2) 2 E) :
    ∃ v : H (1/2) (Complexified E), ⇑(Hs.physical half_nonneg v) =ᵐ[volume]
        (fun x => m x • embed (Hs.realPhysical half_nonneg u x)) ∧
      ‖v‖ₑ ≤ ENNReal.ofReal cost * size m g * ‖u‖ₑ := by
  obtain ⟨v,hv,hb⟩ := complex_product C hm hg hw u.val
  rw [← Hs.embedL2_realPhysical] at hv
  refine ⟨v,?_,hb⟩
  filter_upwards [hv,Sobolev.embedL2_ae (Hs.realPhysical half_nonneg u)] with x he hh
  rw [he,hh]

end Real
end Curvature.Optical.Massive.Multiplier
