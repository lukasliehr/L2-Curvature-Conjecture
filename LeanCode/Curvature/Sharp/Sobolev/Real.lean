import Curvature.Sharp.Sobolev.FirstOrder
import Curvature.Sobolev.RealSobolev

/-!
# Real positive-order embeddings

Use the isometric complexification of the real target both
for the physical section and for each weak derivative.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_norm (hs : 0 ≤ s) (f : Hs.realSpace s 2 E) (r : ℝ≥0∞) :
    eLpNorm ⇑(Hs.realPhysical hs f) r volume =
      eLpNorm ⇑(Hs.physical hs f.val) r volume := by
  apply eLpNorm_congr_norm_ae
  filter_upwards [Hs.realPhysical_embed hs f] with x hx
  rw [← hx,LinearIsometry.norm_map]

theorem real_embedding (hs : s ∈ Ioo (0:ℝ) 1) (f : Hs.realSpace s 2 E) :
    eLpNorm ⇑(Hs.realPhysical hs.1.le f) (ENNReal.ofReal (p s)) volume ≤
      ENNReal.ofReal (C s) * ‖f‖ₑ := by
  rw [real_norm]
  exact embedding hs f.val

theorem real_mem (hs : s ∈ Ioo (0:ℝ) 1) (f : Hs.realSpace s 2 E) :
    MemLp ⇑(Hs.realPhysical hs.1.le f) (ENNReal.ofReal (p s)) volume :=
  ⟨(Lp.memLp _).1,(real_embedding hs f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)⟩

theorem real_four (f : Hs.realSpace (1/2) 2 E) :
    eLpNorm ⇑(Hs.realPhysical half_range.1.le f) 4 volume ≤ ENNReal.ofReal (C (1/2)) * ‖f‖ₑ := by
  rw [real_norm]
  exact four f.val

theorem real_order_one {r : ℝ} (hr : 2 ≤ r) (f : Hs.realSpace 1 2 E) :
    eLpNorm ⇑(Hs.realPhysical zero_le_one f) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (4*√r) * ‖f‖ₑ := by
  rw [real_norm]
  exact order_one hr f.val

theorem real_homogeneous (hs : s ∈ Ioo (0:ℝ) 1) (f : Hs.realSpace 1 2 E)
    (g : L2Class 2 (Gradient 2 E)) (hg : HasWeakGradient ⊤ (Hs.realPhysical zero_le_one f) g) :
    eLpNorm ⇑(Hs.realPhysical zero_le_one f) (ENNReal.ofReal (p s)) volume ≤
      ENNReal.ofReal (C s) * (‖Hs.realPhysical zero_le_one f‖ₑ ^ (1-s) * ‖g‖ₑ ^ s) := by
  have he := hg.embed
  rw [Hs.embedL2_realPhysical] at he
  have h := homogeneous hs f.val _ he
  rw [← ofReal_norm,← ofReal_norm,Sobolev.norm_embedGradientL2] at h
  rw [real_norm,← ofReal_norm,← ofReal_norm,Hs.realPhysical_norm]
  exact h

theorem real_four_sq (f : Hs.realSpace 1 2 E) (g : L2Class 2 (Gradient 2 E))
    (hg : HasWeakGradient ⊤ (Hs.realPhysical zero_le_one f) g) :
    eLpNorm ⇑(Hs.realPhysical zero_le_one f) 4 volume ^ 2 ≤
      ENNReal.ofReal (C (1/2)) ^ 2 * (‖Hs.realPhysical zero_le_one f‖ₑ * ‖g‖ₑ) := by
  have he := hg.embed
  rw [Hs.embedL2_realPhysical] at he
  have h := four_sq f.val _ he
  rw [← ofReal_norm,← ofReal_norm,Sobolev.norm_embedGradientL2] at h
  rw [real_norm,← ofReal_norm,← ofReal_norm,Hs.realPhysical_norm]
  exact h

end Curvature.Sharp.PlaneSobolev
