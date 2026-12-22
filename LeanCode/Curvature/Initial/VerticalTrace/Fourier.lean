import Curvature.Initial.DiagonalCaps.Bounds
import Curvature.Fourier.Normalization.Gradient
import Curvature.Sobolev.RealSobolev

/-!
# Cartesian first derivatives and the unitary H¹ norm

For `st:fd089-2:traces`, retain the square sum of the three weak
partials in the scalar assembly Fourier convention. Real arrays use
the same isometric inclusion as the initial estimates.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Bounds
open Angular (Sphere Space)
open Parabolic.Graph (Field Plane point pointMap)
open Sobolev (classicalGradient Gradient)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {w : Sphere}

namespace VerticalTrace
open Sobolev (L2Class axis HasWeakGradient Hs)

section Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space → E}

theorem weak_gradient (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    HasWeakGradient ⊤ ((hf.continuous.memLp_of_hasCompactSupport hk (p := 2) (μ := volume)).toLp F)
      ((Sobolev.classicalGradient_memLp hf hk 2).toLp _) := by
  let h := hf.continuous.memLp_of_hasCompactSupport hk (p := 2) (μ := volume)
  let k := Sobolev.classicalGradient_memLp hf hk 2
  refine ⟨((Lp.memLp (h.toLp F)).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun j => ?_⟩
  refine (Sobolev.hasWeakDeriv_of_contDiffOn (Ω := ⊤) (μ := volume) hf.contDiffOn
    (axis j)).congr (ae_restrict_of_ae h.coeFn_toLp.symm) (ae_restrict_of_ae ?_)
  filter_upwards [k.coeFn_toLp] with x hx
  exact congrArg (fun z : Gradient 3 E => z j) hx.symm

end Weak

section Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance 50] InnerProductSpace.complexToReal

theorem gradient_energy [CompleteSpace E] {f : L2Class 3 E} {G : L2Class 3 (Gradient 3 E)}
    (hw : HasWeakGradient ⊤ f G) : Hx 1 f ^ 2 = ‖f‖ₑ ^ 2 + ‖G‖ₑ ^ 2 := by
  obtain ⟨g,hg,_⟩ := Sobolev.weak_gradient_components hw
  obtain ⟨v,rfl⟩ := (Fourier.Normalization.radial_iff_one f).mp
    ((Fourier.Normalization.radial_iff_partials f).mpr fun j => ⟨g j,hg j⟩)
  rw [Hx_sq,Fourier.Normalization.weighted_norm,← ofReal_norm,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _),Hs.norm_one_sq hw,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

theorem complex_energy [FiniteDimensional ℂ E] {F : Space → E}
    (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    DiagonalCaps.H1complex F ^ 2 = eLpNorm F 2 volume ^ 2 +
      eLpNorm (classicalGradient F) 2 volume ^ 2 := by
  classical
  have hm := hf.continuous.memLp_of_hasCompactSupport hk (p := 2) (μ := volume)
  rw [DiagonalCaps.H1complex,dif_pos hm,gradient_energy (weak_gradient hf hk),
    Lp.enorm_toLp hm,Lp.enorm_toLp (Sobolev.classicalGradient_memLp hf hk 2)]

end Complex

theorem real_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Space → E}
    (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    DiagonalCaps.H1real F ^ 2 = eLpNorm F 2 volume ^ 2 +
      eLpNorm (classicalGradient F) 2 volume ^ 2 := by
  classical
  have hm := hf.continuous.memLp_of_hasCompactSupport hk (p := 2) (μ := volume)
  rw [DiagonalCaps.H1real,dif_pos hm,HxReal,gradient_energy (weak_gradient hf hk).embed,
    ← ofReal_norm,← ofReal_norm,Sobolev.norm_embedL2,Sobolev.norm_embedGradientL2,
    ofReal_norm,ofReal_norm,Lp.enorm_toLp hm,Lp.enorm_toLp (Sobolev.classicalGradient_memLp hf hk 2)]

end VerticalTrace
end Curvature.Initial.Bounds
